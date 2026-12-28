package odin_prove

import "core:fmt"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

// A body is executed symbolically, one path at a time and always from the beginning. Conditions which can't be decided
// split the path. Procedures with the result `ok` return false when the path ended: an error was reported, the program
// crashed, or there is nothing more to verify on it.

OPAQUE :: Term(-1)

// `term` is used for booleans, numbers, enumerations, allocators and pointers. Structures have `fields` instead,
// strings and slices have two: a pointer and a length. Nothing is known about other values and their `term` is `OPAQUE`.
Value :: struct {
	term:   Term,
	fields: []Value, // never changed in place
}

Chunk_Kind :: enum {
	Block,
	Arena,
	Predicate,
	Shared, // `pointer in allocator`, unlike the others it isn't owned
}

Chunk :: struct {
	kind:      Chunk_Kind,
	pos:       tokenizer.Pos, // where it was obtained
	pointer:   Term, // of a block or shared memory
	allocator: Term, // not for predicates

	// block
	type:      string, // of `value`, see `memory_type`
	value:     Value,

	// predicate
	predicate: ^Predicate,
	args:      []Value,
}

Lost_Chunk :: struct {
	using chunk: Chunk,
	lost_pos:    tokenizer.Pos,
	reason:      string,
}

Local :: struct {
	entity: int,
	value:  Value,
}

// State of the current path.
State :: struct {
	step:       int, // number of used `steps`
	facts:      [dynamic]Term,
	locals:     [dynamic]Local, // parameters and named results too, only visible ones
	chunks:     [dynamic]Chunk, // owned
	hidden:     [dynamic]Chunk, // owned outside of the loops being executed
	shared:     [dynamic]Chunk, // everything is live, loops don't hide it
	lost:       [dynamic]Lost_Chunk, // only for messages
	given:      [dynamic]Term, // allocators of arenas lost since the last `invalidate`
	params:     []Value,
	allocators: [dynamic]Term, // parameters which the caller doesn't reset during the call
	static:     Term, // stands for an allocator of immutable static data
	live:       Term, // likewise, for memory which the caller only keeps live during the call
	pos:        tokenizer.Pos, // of the current statement
	unfoldings: int, // since the last statement or contract
}

// An answer which the path depends on.
Step :: struct {
	answer:   bool,
	is_split: bool, // the path with the opposite answer is still to be executed
}

// It's only needed for predicates which describe the same memory in different ways. Checking that one follows from the
// other could go on forever.
MAX_UNFOLDINGS :: 16

MAX_SEARCHED_PATHS :: 100 // by `find_state`

Possibility :: enum {
	Impossible, // all cases are contradictory
	Unknown, // a limit was reached
	Possible, // or an error in the assertions was reported
}

// Values which names in an assertion refer to.
Scope :: struct {
	params:  []Value,
	results: []Value,
	owned:   [dynamic]Chunk, // blocks which the assertion has already mentioned, it can't read any other memory
	purpose: string, // for messages, it says what the assertion is for
}

// Reports an error, unless the path can't happen.
fail :: proc(v: ^Verifier, pos: tokenizer.Pos, format: string, args: ..any) {
	if v.stopped || v.solver.failed || proves(v, FALSE) {
		return
	}
	add_diagnostic(v, .Error, pos, format, ..args)
}

// Gives up the whole procedure.
stop_unsupported :: proc(v: ^Verifier, pos: tokenizer.Pos, format: string, args: ..any) {
	if !v.stopped {
		what := fmt.tprintf(format, ..args)
		add_diagnostic(v, .Unproved, pos, "`%s` isn't verified, %s isn't supported yet", v.procedure.name, what)
	}
	v.stopped = true
}

// Copies only what `find_state` changes.
clone_state :: proc(state: State) -> State {
	clone := state
	clone.facts = slice.clone_to_dynamic(state.facts[:])
	clone.chunks = slice.clone_to_dynamic(state.chunks[:])
	clone.shared = slice.clone_to_dynamic(state.shared[:])
	return clone
}

// Everything follows from contradictory assumptions, so nothing would be verified. This looks for a case which isn't
// contradictory: it adds requirements from `contracts` to the state and unfolds all predicates, until none is left.
// With `with_ensures` it continues with the state after a call of `v.procedure`. The current state doesn't change.
find_state :: proc(v: ^Verifier, state: State, contracts: []Contract = nil, with_ensures := false) -> Possibility {
	// Predicates are unfolded only at the end, so a contradiction outside of them is found before unfolding without end.
	try_path :: proc(v: ^Verifier, contracts: []Contract, with_ensures: bool) -> Possibility {
		scope := Scope{params = v.params}
		for contract in contracts {
			if contract.kind != .Ensures && !produce(v, &scope, contract.assertion) {
				return .Impossible if proves(v, FALSE) else .Possible
			}
		}
		if with_ensures {
			// `ensures` describe all memory which is left to the caller, only facts about values stay.
			clear(&v.chunks)
			clear(&v.shared)
			scope = {params = v.params, results = make([]Value, len(v.procedure.results))}
			for result, i in v.procedure.results {
				scope.results[i] = make_value(v, result.type)
			}
			for contract in contracts {
				if contract.kind != .Requires && !produce(v, &scope, contract.assertion) {
					return .Impossible if proves(v, FALSE) else .Possible
				}
			}
		}
		for {
			if proves(v, FALSE) {
				return .Impossible
			}
			index := -1
			for chunk, i in v.chunks {
				if chunk.kind == .Predicate {
					index = i
					break
				}
			}
			if index < 0 {
				return .Possible
			}
			if v.unfoldings == MAX_UNFOLDINGS {
				return .Unknown
			}
			if !unfold(v, index) {
				return .Impossible if proves(v, FALSE) else .Possible
			}
		}
	}

	saved_state, saved_steps, saved_symbols := v.state, v.steps, v.solver.symbols
	was_failed, diagnostic_count := v.procedure.failed, len(v.p.diagnostics)
	v.steps = make([dynamic]Step)
	defer {
		v.state, v.steps, v.solver.symbols = saved_state, saved_steps, saved_symbols
	}

	result := Possibility.Impossible
	for _ in 0 ..< MAX_SEARCHED_PATHS {
		v.state = clone_state(state)
		v.solver.symbols = saved_symbols
		v.step, v.unfoldings = 0, 0
		possibility := try_path(v, contracts, with_ensures)
		if v.stopped { // it's reported when the assertion is really used
			resize(&v.p.diagnostics, diagnostic_count)
			v.stopped, v.procedure.failed = false, was_failed
			return .Possible
		}
		result = max(result, possibility)
		for len(v.steps) > 0 && !v.steps[len(v.steps) - 1].is_split {
			pop(&v.steps)
		}
		if result == .Possible || len(v.steps) == 0 {
			return result
		}
		v.steps[len(v.steps) - 1] = {answer = false}
	}
	return .Unknown
}

// Several paths can lead to the same error.
add_diagnostic :: proc(v: ^Verifier, kind: Diagnostic_Kind, pos: tokenizer.Pos, format: string, args: ..any) {
	v.procedure.failed = true
	for d in v.p.diagnostics {
		if d.kind == kind && d.pos == pos {
			return
		}
	}
	context.allocator = v.allocator
	report(v.p, kind, pos, format, ..args)
}

proves :: proc(v: ^Verifier, goal: Term) -> bool {
	if goal == TRUE {
		return true
	}
	if v.step == len(v.steps) {
		append(&v.steps, Step{answer = prove(v.solver, v.facts[:], goal) == .Proved})
	}
	v.step += 1
	return v.steps[v.step - 1].answer
}

assume :: proc(v: ^Verifier, fact: Term) {
	if fact != TRUE {
		append(&v.facts, fact)
	}
}

// Splits the path when both answers are possible.
decide :: proc(v: ^Verifier, condition: Term) -> bool {
	if condition == TRUE || condition == FALSE {
		return condition == TRUE
	}
	negated := make_not(v.solver, condition)
	if v.step == len(v.steps) {
		step := Step{answer = true}
		if prove(v.solver, v.facts[:], condition) != .Proved {
			step.answer = prove(v.solver, v.facts[:], negated) != .Proved
			step.is_split = step.answer
		}
		append(&v.steps, step)
	}
	v.step += 1
	answer := v.steps[v.step - 1].answer
	assume(v, condition if answer else negated)
	return answer
}

is_null :: proc(v: ^Verifier, pointer: Term) -> Term {
	return make_equal(v.solver, pointer, make_integer(v.solver, 0))
}

make_value :: proc(v: ^Verifier, type: string, is_zero := false) -> Value {
	_, kind := resolve_type(v.p, type)
	switch kind {
	case .Boolean:
		return {term = FALSE if is_zero else make_symbol(v.solver, .Bool)}
	case .Number, .Enum, .Pointer, .Allocator, .Nil:
		return {term = make_integer(v.solver, 0) if is_zero || kind == .Nil else make_symbol(v.solver, .Int)}
	case .Struct:
		fields := struct_fields(v.p, type)
		value := Value{OPAQUE, make([]Value, len(fields))}
		for field, i in fields {
			value.fields[i] = make_value(v, field.type, is_zero)
		}
		return value
	case .String, .Slice:
		value := Value{OPAQUE, make([]Value, 2)}
		for &field in value.fields {
			field.term = make_integer(v.solver, 0) if is_zero else make_symbol(v.solver, .Int)
		}
		return value
	case .Unknown:
	}
	return {term = OPAQUE}
}

// The pointer in a pointer, a string or a slice.
data_pointer :: proc(value: Value) -> Term {
	return value.fields[0].term if len(value.fields) > 0 else value.term
}

// Whether a string or a slice has no elements, or a pointer is `nil`.
is_empty :: proc(v: ^Verifier, value: Value) -> Term {
	size := value.fields[1].term if len(value.fields) > 0 else value.term
	return make_equal(v.solver, size, make_integer(v.solver, 0))
}

// Whether the value refers to no memory.
proves_no_memory :: proc(v: ^Verifier, value: Value) -> bool {
	return proves(v, is_empty(v, value)) || proves(v, is_null(v, data_pointer(value)))
}

// The type of memory to which a pointer, a string or a slice refers. Elements aren't tracked, so their type has a form
// which `resolve_type` doesn't know.
memory_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	#partial switch kind {
	case .Pointer:
		return definition[1:]
	case .String:
		return "[..]u8"
	case .Slice:
		return strings.concatenate({"[..]", definition[2:]})
	}
	return ""
}

pointed_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	return definition[1:] if kind == .Pointer else ""
}

proves_same :: proc(v: ^Verifier, a, b: Value) -> bool {
	if len(a.fields) > 0 && len(a.fields) == len(b.fields) {
		for field, i in a.fields {
			proves_same(v, field, b.fields[i]) or_return
		}
		return true
	}
	return a.term != OPAQUE && b.term != OPAQUE && proves(v, make_equal(v.solver, a.term, b.term))
}

add_block :: proc(v: ^Verifier, block: Chunk) {
	assume(v, make_not(v.solver, is_null(v, block.pointer)))
	for chunk in v.chunks {
		if chunk.kind == .Block {
			assume(v, make_not(v.solver, make_equal(v.solver, chunk.pointer, block.pointer)))
		}
	}
	append(&v.chunks, block)
}

lose_chunk :: proc(v: ^Verifier, index: int, reason: string) {
	append(&v.lost, Lost_Chunk{v.chunks[index], v.pos, reason})
	ordered_remove(&v.chunks, index)
}

// Whether the assertion owns `arena` of the parameter: in some cases, or with `always` in all of them.
owns_arena :: proc(assertion: ^Assertion, param: int, always: bool) -> bool {
	Visited :: struct {
		predicate: ^Predicate,
		param:     int,
	}
	search :: proc(visited: ^[dynamic]Visited, assertion: ^Assertion, param: int, always: bool) -> bool {
		#partial switch assertion.kind {
		case .And:
			for part in assertion.parts {
				if search(visited, part, param, always) {
					return true
				}
			}
		case .Or: // comparisons own nothing
			return !always && search(visited, assertion.parts[len(assertion.parts) - 1], param, always)
		case .Arena:
			value := assertion.values[0]
			return value.root == .Param && value.index == param && len(value.steps) == 0
		case .Predicate:
			for value, i in assertion.values {
				inner := Visited{assertion.predicate, i}
				is_param := value.root == .Param && value.index == param && len(value.steps) == 0
				if !is_param || slice.contains(visited[:], inner) {
					continue
				}
				append(visited, inner)
				if search(visited, assertion.predicate.body, i, always) {
					return true
				}
			}
		}
		return false
	}
	visited: [dynamic]Visited
	return search(&visited, assertion, param, always)
}

// Allocators which can be used. An owned arena is different from arenas of all the others.
usable_allocators :: proc(v: ^Verifier) -> []Term {
	usable := slice.clone_to_dynamic(v.allocators[:])
	for chunks in ([][]Chunk{v.chunks[:], v.hidden[:]}) {
		for chunk in chunks {
			#partial switch chunk.kind {
			case .Arena:
				append(&usable, chunk.allocator)
			case .Predicate:
				for arg, i in chunk.args {
					if owns_arena(chunk.predicate.body, i, always = true) {
						append(&usable, arg.term)
					}
				}
			}
		}
	}
	return usable[:]
}

is_usable :: proc(v: ^Verifier, allocator: Term) -> bool {
	usable := usable_allocators(v)
	if slice.contains(usable, allocator) {
		return true
	}
	for other in usable {
		if proves(v, make_equal(v.solver, other, allocator)) {
			return true
		}
	}
	return false
}

// Arenas in `given` could have been reset. Different values of `Allocator` can use the same arena, so only memory from
// allocators which are still usable stays live. It must be called after the whole contract is consumed, because its
// other parts can talk about memory from these arenas.
invalidate :: proc(v: ^Verifier, reason: string) {
	is_live :: proc(v: ^Verifier, allocator: Term, reason: string) -> (ok: bool, full_reason: string) {
		if is_usable(v, allocator) {
			return true, ""
		}
		for given in v.given {
			if proves(v, make_equal(v.solver, given, allocator)) {
				return false, reason
			}
		}
		return false, fmt.aprintf("%s, `%s` may be the same arena as `%s`", reason, describe_term(v, allocator),
		                          describe_term(v, v.given[0]))
	}

	if len(v.given) == 0 {
		return
	}
	for chunks in ([]^[dynamic]Chunk{&v.chunks, &v.shared}) {
		for i := 0; i < len(chunks); {
			chunk := chunks[i]
			ok, full_reason := true, ""
			#partial switch chunk.kind {
			case .Block, .Shared:
				ok, full_reason = is_live(v, chunk.allocator, reason)
			case .Predicate:
				for param, j in chunk.predicate.params {
					if _, kind := resolve_type(v.p, param.type); ok && kind == .Allocator {
						ok, full_reason = is_live(v, chunk.args[j].term, reason)
					}
				}
			}
			if ok {
				i += 1
				continue
			}
			append(&v.lost, Lost_Chunk{chunk, v.pos, full_reason})
			ordered_remove(chunks, i)
		}
	}
	clear(&v.given)
}

// Returns an index to `shared` or -1. Without `allocator` it finds memory from all of them. Static data are in all of
// them.
find_shared :: proc(v: ^Verifier, pointer: Term, allocator := OPAQUE) -> int {
	for chunk, i in v.shared {
		is_wanted := allocator == OPAQUE || chunk.allocator == allocator || chunk.allocator == v.static
		if chunk.pointer == pointer && is_wanted {
			return i
		}
	}
	for chunk, i in v.shared {
		if !proves(v, make_equal(v.solver, chunk.pointer, pointer)) {
			continue
		}
		is_wanted := allocator == OPAQUE || chunk.allocator == v.static
		if is_wanted || proves(v, make_equal(v.solver, chunk.allocator, allocator)) {
			return i
		}
	}
	return -1
}

// Pointers in the value are `in allocator`.
add_shared :: proc(v: ^Verifier, value: Value, type: string, allocator: Term, pos: tokenizer.Pos) {
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Pointer, .String, .Slice:
		pointer := data_pointer(value)
		if pointer == OPAQUE {
			return
		}
		for chunk in v.shared {
			if chunk.pointer == pointer && chunk.allocator == allocator {
				return
			}
		}
		append(&v.shared, Chunk{kind = .Shared, pos = pos, pointer = pointer, allocator = allocator})
	case .Struct:
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				add_shared(v, value.fields[i], field.type, allocator, pos)
			}
		}
	}
}

// Checks that all pointers in the value are `in allocator`. Owned blocks are moved there for good, together with everything
// they point to. It never happens for `v.live`, because no block is from it. `purpose` is for messages.
check_shared :: proc(
	v: ^Verifier, value: Value, type: string, allocator: Term, pos: tokenizer.Pos, purpose: string,
) -> (ok: bool) {
	_, kind := resolve_type(v.p, type)
	switch kind {
	case .Nil, .Boolean, .Number, .Enum, .Allocator:
		return true
	case .Struct:
		fields := struct_fields(v.p, type)
		if len(fields) == len(value.fields) {
			for field, i in fields {
				check_shared(v, value.fields[i], field.type, allocator, pos, purpose) or_return
			}
			return true
		}
	case .Pointer, .String, .Slice:
		pointer := data_pointer(value)
		if pointer == OPAQUE {
			break
		}
		if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {
			return true
		}
		index := find_block(v, pointer, memory_type(v.p, type))
		wanted := describe_chunk(v, {kind = .Shared, pointer = pointer, allocator = allocator})
		if index < 0 {
			// Unfolding could have helped.
			if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {
				return true
			}
			fail(v, pos, "%s, but `%s` isn't proved%s", purpose, wanted, explain_missing(v, .Shared, pointer))
			return
		}
		block := v.chunks[index]
		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {
			fail(v, pos, "%s, but `%s` isn't proved, only `%s` is", purpose, wanted, describe_chunk(v, block))
			return
		}
		if definition, _ := resolve_type(v.p, type); kind == .Slice && !is_plain(v.p, definition[2:]) {
			stop_unsupported(v, pos, "`%s` where elements of the owned slice have type `%s`", wanted, definition[2:])
			return
		}
		lose_chunk(v, index, fmt.aprintf("only `%s` is left", wanted))
		add_shared(v, value, type, allocator, pos) // first, because blocks can point to each other
		if kind != .Pointer {
			return true
		}
		inner_purpose := fmt.aprintf("`%s` needs the same for all its pointers", wanted)
		return check_shared(v, block.value, block.type, allocator, pos, inner_purpose)
	case .Unknown:
	}
	text := type if type != "" else "unknown"
	stop_unsupported(v, pos, "value of type `%s` in memory which is `in %s`", text, describe_term(v, allocator))
	return
}

// A pointer, a string or a slice in a parameter which contracts give no memory to, so the memory must only be live
// during the call, including everything reachable from it. The callee can't store pointers there.
Live_Value :: struct {
	param: int,
	name:  string,
	value: Value,
	type:  string,
}

Live_Visited :: struct {
	pointers:   [dynamic]Term,
	predicates: [dynamic]^Predicate, // unfolded ones
}

live_values :: proc(v: ^Verifier, procedure: ^Procedure, args: []Value) -> []Live_Value {
	collect_mentioned :: proc(p: ^Program, paths: ^[dynamic]Path, assertion: ^Assertion) {
		for part in assertion.parts {
			collect_mentioned(p, paths, part)
		}
		#partial switch assertion.kind {
		case .Owns, .In:
			append(paths, assertion.values[0])
		case .Predicate:
			append(paths, ..assertion.values)
		}
	}
	collect_live :: proc(
		v: ^Verifier, live: ^[dynamic]Live_Value, mentioned: []Path, candidate: Live_Value, steps: []string,
	) {
		is_mentioned: for path in mentioned {
			if path.root != .Param || path.index != candidate.param || len(path.steps) > len(steps) {
				continue
			}
			for step, i in path.steps {
				if step != steps[i] {
					continue is_mentioned
				}
			}
			return
		}
		_, kind := resolve_type(v.p, candidate.type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
		case .Pointer, .String, .Slice, .Unknown:
			append(live, candidate)
		case .Struct:
			fields := struct_fields(v.p, candidate.type)
			if len(fields) != len(candidate.value.fields) {
				append(live, candidate)
				return
			}
			for field, i in fields {
				inner_steps := slice.clone_to_dynamic(steps)
				append(&inner_steps, field.name)
				name := strings.concatenate({candidate.name, ".", field.name})
				inner := Live_Value{candidate.param, name, candidate.value.fields[i], field.type}
				collect_live(v, live, mentioned, inner, inner_steps[:])
			}
		}
	}

	mentioned: [dynamic]Path
	if procedure.proof != nil {
		for contract in procedure.proof.contracts {
			if contract.kind != .Ensures {
				collect_mentioned(v.p, &mentioned, contract.assertion)
			}
		}
	}
	live: [dynamic]Live_Value
	for param, i in procedure.params {
		collect_live(v, &live, mentioned[:], {i, param.name, args[i], param.type}, nil)
	}
	return live[:]
}

// Checks that all memory reachable from the value is live. It must be called when only memory which the callee can't
// free is left. The callee can change numbers there, so they are forgotten in owned blocks. `purpose` is for messages.
check_live :: proc(
	v: ^Verifier, visited: ^Live_Visited, value: Value, type: string, pos: tokenizer.Pos, purpose: string,
) -> (ok: bool) {
	forget_numbers :: proc(v: ^Verifier, value: Value, type: string) -> Value {
		_, kind := resolve_type(v.p, type)
		#partial switch kind {
		case .Boolean, .Number, .Enum:
			return make_value(v, type)
		case .Struct:
			new_value := Value{OPAQUE, slice.clone(value.fields)}
			for field, i in struct_fields(v.p, type) {
				if i < len(value.fields) {
					new_value.fields[i] = forget_numbers(v, value.fields[i], field.type)
				}
			}
			return new_value
		}
		return value
	}

	definition, kind := resolve_type(v.p, type)
	switch kind {
	case .Nil, .Boolean, .Number, .Enum, .Allocator:
		return true
	case .Struct:
		fields := struct_fields(v.p, type)
		if len(fields) == len(value.fields) {
			for field, i in fields {
				check_live(v, visited, value.fields[i], field.type, pos, purpose) or_return
			}
			return true
		}
	case .Pointer, .String, .Slice:
		pointer := data_pointer(value)
		if pointer == OPAQUE {
			break
		}
		if slice.contains(visited.pointers[:], pointer) || proves_no_memory(v, value) || find_shared(v, pointer) >= 0 {
			return true
		}
		for chunk in v.chunks {
			for arg, i in chunk.args {
				if memory_type(v.p, chunk.predicate.params[i].type) == "" {
					continue
				}
				is_same := proves(v, make_equal(v.solver, data_pointer(arg), pointer))
				if !is_same {
					continue
				}
				if keeps_live(v.p, chunk.predicate, i) {
					return true
				}
				if slice.contains(visited.predicates[:], chunk.predicate) { // unfolding it again wouldn't help
					fail(v, pos, "%s, but predicate `%s` doesn't say it about all pointers in its memory", purpose,
					     chunk.predicate.name)
					return
				}
				append(&visited.predicates, chunk.predicate)
			}
		}
		index := find_block(v, pointer, memory_type(v.p, type), can_split = false)
		if index < 0 {
			if proves_no_memory(v, value) || find_shared(v, pointer) >= 0 {
				return true
			}
			fail(v, pos, "%s, but `%s` isn't proved to be in live memory%s", purpose, describe_term(v, pointer),
			     explain_missing(v, .Block, pointer))
			return
		}
		append(&visited.pointers, pointer)
		if kind != .Pointer {
			if kind == .Slice && !is_plain(v.p, definition[2:]) {
				stop_unsupported(v, pos, "passing an owned slice with elements of type `%s`", definition[2:])
				return
			}
			return true
		}
		contents, contents_type := v.chunks[index].value, v.chunks[index].type
		contents = forget_numbers(v, contents, contents_type)
		v.chunks[index].value = contents // a copy must be passed on, because chunks can move
		return check_live(v, visited, contents, contents_type, pos, purpose)
	case .Unknown:
	}
	text := type if type != "" else "unknown"
	stop_unsupported(v, pos, "passing memory which contains a value of type `%s`", text)
	return
}

// Whether everything reachable from the parameter is live as long as the predicate holds.
keeps_live :: proc(p: ^Program, predicate: ^Predicate, param: int) -> bool {
	Visited :: struct {
		predicate: ^Predicate,
		param:     int,
	}
	is_path :: proc(path: Path, param: int, steps: []string) -> bool {
		return path.root == .Param && path.index == param && slice.equal(path.steps, steps)
	}
	says_empty :: proc(assertion: ^Assertion, param: int, steps: []string) -> bool {
		if assertion.kind != .Equal {
			return false
		}
		a, b := assertion.values[0], assertion.values[1]
		return (b.root == .Nil || b.root == .Empty_String) && is_path(a, param, steps)
	}
	// `known` are assertions which hold together, `steps` lead from the parameter to a value of the type.
	search :: proc(
		p: ^Program, visited: ^[dynamic]Visited, known: []^Assertion, param: int, steps: []string, type: string,
	) -> bool {
		search_fields :: proc(
			p: ^Program, visited: ^[dynamic]Visited, known: []^Assertion, param: int, steps: []string, type: string,
		) -> bool {
			fields := struct_fields(p, type)
			for field in fields {
				inner := slice.clone_to_dynamic(steps)
				append(&inner, field.name)
				search(p, visited, known, param, inner[:], field.type) or_return
			}
			return len(fields) > 0
		}

		definition, kind := resolve_type(p, type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
			return true
		case .Unknown:
			return false
		case .Pointer, .String, .Slice, .Struct:
		}
		for assertion, i in known {
			switch assertion.kind {
			case .Not_Equal, .Arena, .Live:
			case .Equal:
				if says_empty(assertion, param, steps) {
					return true
				}
			case .And:
				inner := slice.clone_to_dynamic(known[:i])
				append(&inner, ..known[i + 1:])
				append(&inner, ..assertion.parts)
				return search(p, visited, inner[:], param, steps, type)
			case .In:
				if is_path(assertion.values[0], param, steps) {
					return true
				}
			case .Owns:
				if !is_path(assertion.values[0], param, steps) {
					continue
				}
				if kind != .Pointer {
					return kind == .String || is_plain(p, definition[2:])
				}
				if _, pointed_kind := resolve_type(p, definition[1:]); pointed_kind == .Struct {
					return search_fields(p, visited, known, param, steps, definition[1:])
				}
				inner := slice.clone_to_dynamic(steps)
				append(&inner, "^")
				return search(p, visited, known, param, inner[:], definition[1:])
			case .Predicate:
				for value, j in assertion.values {
					if !is_path(value, param, steps) {
						continue
					}
					// Structures in memory are finite, so it's enough when each step keeps the memory live.
					next := Visited{assertion.predicate, j}
					if slice.contains(visited[:], next) {
						return true
					}
					count := len(visited)
					append(visited, next)
					if search(p, visited, {assertion.predicate.body}, j, nil, assertion.predicate.params[j].type) {
						return true
					}
					resize(visited, count) // answers which relied on it are forgotten too
				}
			case .Or:
				last := len(assertion.parts) - 1
				is_guard := true // other cases say that there is no memory
				for part in assertion.parts[:last] {
					is_guard &&= says_empty(part, param, steps)
				}
				if !is_guard {
					continue
				}
				inner := slice.clone_to_dynamic(known[:i])
				append(&inner, ..known[i + 1:])
				append(&inner, assertion.parts[last])
				if search(p, visited, inner[:], param, steps, type) {
					return true
				}
			}
		}
		return kind == .Struct && search_fields(p, visited, known, param, steps, type)
	}
	visited: [dynamic]Visited
	append(&visited, Visited{predicate, param})
	return search(p, &visited, {predicate.body}, param, nil, predicate.params[param].type)
}

eval_path :: proc(v: ^Verifier, scope: ^Scope, path: Path) -> (value: Value, ok: bool) {
	switch path.root {
	case .Unbound:
		unreachable()
	case .Nil:
		value.term = make_integer(v.solver, 0)
	case .Empty_String:
		value = make_value(v, "string", is_zero = true)
	case .Param:
		value = scope.params[path.index]
	case .Result:
		value = scope.results[path.index]
	case .Local:
		value = find_local(v, path.index).value
	}
	steps: for step, i in path.steps {
		type := path.types[i]
		if pointed := pointed_type(v.p, type); pointed != "" {
			type = pointed
			found := false
			for block in scope.owned {
				if block.type == type && proves(v, make_equal(v.solver, block.pointer, value.term)) {
					value, found = block.value, true
					break
				}
			}
			if !found {
				fail(v, path.pos, "`%s` can't be read here, `owns` for its memory must precede in the same assertion",
				     path_text(path))
				return
			}
		}
		if step != "^" {
			value = field_value(v, value, type, step)
		}
	}
	return value, true
}

field_value :: proc(v: ^Verifier, value: Value, struct_type, name: string) -> Value {
	for field, i in struct_fields(v.p, struct_type) {
		if field.name == name && i < len(value.fields) {
			return value.fields[i]
		}
	}
	return {term = OPAQUE}
}

eval_comparison :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (condition: Term, ok: bool) {
	a := eval_path(v, scope, assertion.values[0]) or_return
	b := eval_path(v, scope, assertion.values[1]) or_return
	if assertion.values[0].root == .Empty_String {
		condition = is_empty(v, b)
	} else if assertion.values[1].root == .Empty_String {
		condition = is_empty(v, a)
	} else {
		condition = make_equal(v.solver, data_pointer(a), data_pointer(b)) // empty slices don't have to be `nil`
	}
	return make_not(v.solver, condition) if assertion.kind == .Not_Equal else condition, true
}

// Evaluates `owns`, `in` or `live`. The chunk has no `value`, it's returned separately.
eval_memory :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (chunk: Chunk, value: Value, ok: bool) {
	path := assertion.values[0]
	value = eval_path(v, scope, path) or_return
	allocator := v.live
	if assertion.kind != .Live {
		allocator = (eval_path(v, scope, assertion.values[1]) or_return).term
	}
	chunk = {
		kind      = .Block if assertion.kind == .Owns else .Shared,
		pos       = v.pos,
		pointer   = data_pointer(value),
		allocator = allocator,
		type      = memory_type(v.p, path.types[len(path.steps)]),
	}
	if chunk.pointer == OPAQUE || chunk.allocator == OPAQUE {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return chunk, value, true
}

eval_arena :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (arena: Chunk, ok: bool) {
	allocator := eval_path(v, scope, assertion.values[0]) or_return
	if allocator.term == OPAQUE {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return {kind = .Arena, pos = v.pos, allocator = allocator.term}, true
}

eval_predicate :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (chunk: Chunk, ok: bool) {
	chunk = {kind = .Predicate, pos = v.pos, predicate = assertion.predicate}
	chunk.args = make([]Value, len(assertion.values))
	for value, i in assertion.values {
		chunk.args[i] = eval_path(v, scope, value) or_return
		if chunk.args[i].term == OPAQUE && len(chunk.args[i].fields) == 0 {
			stop_unsupported(v, value.pos, "argument `%s`", path_text(value))
			return
		}
	}
	return chunk, true
}

// Adds what the assertion says to the state.
produce :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (ok: bool) {
	switch assertion.kind {
	case .And:
		for part in assertion.parts {
			produce(v, scope, part) or_return
		}
	case .Or:
		last := len(assertion.parts) - 1
		for part in assertion.parts[:last] {
			if decide(v, eval_comparison(v, scope, part) or_return) {
				return true
			}
		}
		return produce(v, scope, assertion.parts[last])
	case .Equal, .Not_Equal:
		assume(v, eval_comparison(v, scope, assertion) or_return)
	case .Owns:
		block, value := eval_memory(v, scope, assertion) or_return
		assume(v, make_not(v.solver, is_empty(v, value)))
		block.value = make_value(v, block.type)
		add_block(v, block)
		append(&scope.owned, block)
	case .Predicate:
		append(&v.chunks, eval_predicate(v, scope, assertion) or_return)
	case .In, .Live:
		shared, _ := eval_memory(v, scope, assertion) or_return
		if shared.pointer != make_integer(v.solver, 0) {
			append(&v.shared, shared)
		}
	case .Arena:
		arena := eval_arena(v, scope, assertion) or_return
		for other in usable_allocators(v) {
			assume(v, make_not(v.solver, make_equal(v.solver, other, arena.allocator)))
		}
		append(&v.chunks, arena)
	}
	return true
}

// Checks that the assertion holds and removes memory which it owns. If the path continues, `invalidate` must follow.
consume :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (ok: bool) {
	switch assertion.kind {
	case .And:
		for part in assertion.parts {
			consume(v, scope, part) or_return
		}
	case .Or:
		last := len(assertion.parts) - 1
		for part in assertion.parts[:last] {
			if decide(v, eval_comparison(v, scope, part) or_return) {
				return true
			}
		}
		return consume(v, scope, assertion.parts[last])
	case .Equal, .Not_Equal:
		if !proves(v, eval_comparison(v, scope, assertion) or_return) {
			fail(v, v.pos, "%s, but `%s` isn't proved", scope.purpose, assertion_text(assertion))
			return
		}
	case .Owns:
		wanted, _ := eval_memory(v, scope, assertion) or_return
		index := find_block(v, wanted.pointer, wanted.type)
		if index < 0 {
			fail(v, v.pos, "%s, but `%s` isn't proved%s", scope.purpose, describe_chunk(v, wanted),
			     explain_missing(v, .Block, wanted.pointer))
			return
		}
		block := v.chunks[index]
		if !proves(v, make_equal(v.solver, block.allocator, wanted.allocator)) {
			fail(v, v.pos, "%s, but `%s` isn't proved, only `%s` is", scope.purpose, describe_chunk(v, wanted),
			     describe_chunk(v, block))
			return
		}
		lose_chunk(v, index, scope.purpose)
		append(&scope.owned, block)
	case .Predicate:
		wanted := eval_predicate(v, scope, assertion) or_return
		candidates: for chunk, i in v.chunks {
			if chunk.kind != .Predicate || chunk.predicate != wanted.predicate {
				continue
			}
			for arg, j in chunk.args {
				if !proves_same(v, arg, wanted.args[j]) {
					continue candidates
				}
			}
			for arg, j in chunk.args {
				if owns_arena(chunk.predicate.body, j, always = false) {
					append(&v.given, arg.term)
				}
			}
			lose_chunk(v, i, scope.purpose)
			return true
		}
		inner := Scope{params = wanted.args, purpose = scope.purpose}
		return consume(v, &inner, wanted.predicate.body)
	case .In, .Live:
		wanted, value := eval_memory(v, scope, assertion) or_return
		path := assertion.values[0]
		type := path.types[len(path.steps)]
		check_shared(v, value, type, wanted.allocator, v.pos, scope.purpose) or_return
	case .Arena:
		wanted := eval_arena(v, scope, assertion) or_return
		index := find_arena(v, wanted.allocator)
		if index < 0 {
			fail(v, v.pos, "%s, but `%s` isn't proved%s", scope.purpose, describe_chunk(v, wanted),
			     explain_missing(v, .Arena, wanted.allocator))
			return
		}
		append(&v.given, wanted.allocator)
		lose_chunk(v, index, scope.purpose)
	}
	return true
}

// Pointers which the predicate may own or share, except for those read from its memory.
predicate_pointers :: proc(v: ^Verifier, predicate: ^Predicate, args: []Value) -> []Term {
	eval_arg :: proc(v: ^Verifier, args: []Value, path: Path) -> Value {
		if path.root != .Param {
			return {term = OPAQUE}
		}
		value := args[path.index]
		for step, i in path.steps {
			// It's `OPAQUE` when `path.types[i]` is a pointer.
			value = field_value(v, value, path.types[i], step)
		}
		return value
	}
	collect :: proc(v: ^Verifier, pointers: ^[dynamic]Term, assertion: ^Assertion, args: []Value, depth: int) {
		#partial switch assertion.kind {
		case .And, .Or:
			for part in assertion.parts {
				collect(v, pointers, part, args, depth)
			}
		case .Owns, .In:
			if pointer := data_pointer(eval_arg(v, args, assertion.values[0])); pointer != OPAQUE {
				append(pointers, pointer)
			}
		case .Predicate:
			if depth == 0 {
				return // predicates can use each other forever
			}
			inner_args := make([]Value, len(assertion.values))
			for path, i in assertion.values {
				inner_args[i] = eval_arg(v, args, path)
			}
			collect(v, pointers, assertion.predicate.body, inner_args, depth - 1)
		}
	}
	pointers: [dynamic]Term
	collect(v, &pointers, predicate.body, args, 4)
	return pointers[:]
}

// Replaces the predicate by its body. Returns false also when it was unfolded too many times.
unfold :: proc(v: ^Verifier, index: int) -> (ok: bool) {
	if v.unfoldings == MAX_UNFOLDINGS {
		return false
	}
	v.unfoldings += 1
	chunk := v.chunks[index]
	ordered_remove(&v.chunks, index)
	scope := Scope{params = chunk.args}
	first, first_shared := len(v.chunks), len(v.shared)
	produce(v, &scope, chunk.predicate.body) or_return
	for &added in v.chunks[first:] {
		added.pos = chunk.pos
	}
	for &added in v.shared[first_shared:] {
		added.pos = chunk.pos
	}
	return true
}

// Returns an index to `chunks`, -1 when the arena isn't owned. Unfolds predicates.
find_arena :: proc(v: ^Verifier, allocator: Term) -> int {
	search: for !v.stopped {
		for chunk, i in v.chunks {
			if chunk.kind == .Arena && proves(v, make_equal(v.solver, chunk.allocator, allocator)) {
				return i
			}
		}
		for chunk, i in v.chunks {
			for arg, j in chunk.args {
				if owns_arena(chunk.predicate.body, j, always = false) && proves(v, make_equal(v.solver, arg.term, allocator)) {
					if !unfold(v, i) {
						return -1
					}
					continue search
				}
			}
		}
		break
	}
	return -1
}

// Returns an index to `chunks`, -1 when the block isn't owned. Unfolds predicates. With an empty `type` it finds blocks
// of all types. Unless `can_split` is false, it splits the path when the pointer may be one of several known ones.
find_block :: proc(v: ^Verifier, pointer: Term, type: string, can_split := true) -> int {
	is_type :: proc(v: ^Verifier, chunk: Chunk, type: string) -> bool {
		return type == "" || is_same_type(v.p, chunk.type, type)
	}

	search: for !v.stopped {
		for chunk, i in v.chunks {
			is_candidate := chunk.kind == .Block && is_type(v, chunk, type)
			if is_candidate && proves(v, make_equal(v.solver, chunk.pointer, pointer)) {
				return i
			}
		}
		for chunk, i in v.chunks {
			if chunk.kind != .Predicate {
				continue
			}
			for candidate in predicate_pointers(v, chunk.predicate, chunk.args) {
				if !proves(v, make_equal(v.solver, candidate, pointer)) {
					continue
				}
				if !unfold(v, i) {
					return -1
				}
				continue search
			}
		}
		if find_shared(v, pointer) >= 0 || !can_split {
			break
		}

		// It may still be one of several known pointers, try them one by one.
		for chunk in v.chunks {
			if chunk.kind == .Block {
				if is_type(v, chunk, type) && decide(v, make_equal(v.solver, chunk.pointer, pointer)) {
					continue search
				}
			}
			if chunk.kind != .Predicate {
				continue
			}
			for candidate in predicate_pointers(v, chunk.predicate, chunk.args) {
				if decide(v, make_equal(v.solver, candidate, pointer)) {
					continue search
				}
			}
		}
		break
	}
	return -1
}

// Says what happened to the memory and what is owned instead. `term` is a pointer, or an allocator of a missing arena.
explain_missing :: proc(v: ^Verifier, kind: Chunk_Kind, term: Term) -> string {
	mentions :: proc(v: ^Verifier, chunk: Chunk, kind: Chunk_Kind, term: Term) -> bool {
		switch chunk.kind {
		case .Block, .Shared:
			return kind != .Arena && proves(v, make_equal(v.solver, chunk.pointer, term))
		case .Arena:
			return kind == .Arena && proves(v, make_equal(v.solver, chunk.allocator, term))
		case .Predicate:
			if kind == .Arena {
				for arg, i in chunk.args {
					if owns_arena(chunk.predicate.body, i, always = false) && proves(v, make_equal(v.solver, arg.term, term)) {
						return true
					}
				}
				return false
			}
			for candidate in predicate_pointers(v, chunk.predicate, chunk.args) {
				if proves(v, make_equal(v.solver, candidate, term)) {
					return true
				}
			}
		}
		return false
	}

	b := strings.builder_make()
	is_explained := false
	#reverse for lost in v.lost {
		if mentions(v, lost.chunk, kind, term) {
			fmt.sbprintf(&b, "\n\tlost at %d:%d: %s", lost.lost_pos.line, lost.lost_pos.column, lost.reason)
			is_explained = true
			break
		}
	}
	if !is_explained {
		for chunk in v.hidden {
			if mentions(v, chunk, kind, term) {
				fmt.sbprintf(&b, "\n\t`%s` is owned outside of the loop, but no invariant mentions it",
				             describe_chunk(v, chunk))
				break
			}
		}
	}
	strings.write_string(&b, "\n\towned here: ")
	for chunk, i in v.chunks {
		separator := ", " if i > 0 else ""
		fmt.sbprintf(&b, "%s`%s` (from %d:%d)", separator, describe_chunk(v, chunk), chunk.pos.line, chunk.pos.column)
	}
	if len(v.chunks) == 0 {
		strings.write_string(&b, "nothing")
	}
	is_first := true
	for chunk in v.shared {
		if name := describe_term(v, chunk.pointer); chunk.allocator != v.static && name != "?" && name != "nil" {
			strings.write_string(&b, "\n\tavailable here: " if is_first else ", ")
			fmt.sbprintf(&b, "`%s` (from %d:%d)", describe_chunk(v, chunk), chunk.pos.line, chunk.pos.column)
			is_first = false
		}
	}
	return strings.to_string(b)
}

describe_chunk :: proc(v: ^Verifier, chunk: Chunk) -> string {
	switch chunk.kind {
	case .Block:
		return fmt.aprintf("owns %s from %s", describe_term(v, chunk.pointer), describe_term(v, chunk.allocator))
	case .Shared:
		pointer := describe_term(v, chunk.pointer)
		if chunk.allocator == v.live {
			return fmt.aprintf("live %s", pointer)
		}
		return fmt.aprintf("%s in %s", pointer, describe_term(v, chunk.allocator))
	case .Arena:
		return fmt.aprintf("arena(%s)", describe_term(v, chunk.allocator))
	case .Predicate:
	}
	args := make([]string, len(chunk.args))
	for arg, i in chunk.args {
		args[i] = "?"
		if _, kind := resolve_type(v.p, chunk.predicate.params[i].type); kind != .Struct {
			args[i] = describe_term(v, data_pointer(arg))
			continue
		}
		#reverse for local in v.locals {
			if raw_data(local.value.fields) == raw_data(arg.fields) {
				args[i] = v.p.semantics.entities[local.entity].name
				break
			}
		}
	}
	return fmt.aprintf("%s(%s)", chunk.predicate.name, strings.join(args, ", "))
}

// Finds a name under which the program knows the value.
describe_term :: proc(v: ^Verifier, term: Term, depth := 4) -> string {
	if term == OPAQUE || depth == 0 {
		return "?"
	}
	if term == make_integer(v.solver, 0) {
		return "nil"
	}
	// Returns steps from the value to the term.
	find_steps :: proc(v: ^Verifier, value: Value, type: string, term: Term) -> (steps: string, ok: bool) {
		_, kind := resolve_type(v.p, type)
		if kind != .Struct {
			return "", data_pointer(value) == term
		}
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				if inner, found := find_steps(v, value.fields[i], field.type, term); found {
					return strings.concatenate({".", field.name, inner}), true
				}
			}
		}
		return
	}
	#reverse for local in v.locals {
		entity := v.p.semantics.entities[local.entity]
		if steps, found := find_steps(v, local.value, v.p.semantics.types[entity.type], term); found {
			return strings.concatenate({entity.name, steps})
		}
	}
	in_block :: proc(v: ^Verifier, block: Chunk, term: Term, depth: int) -> string {
		if block.kind != .Block {
			return ""
		}
		steps, found := find_steps(v, block.value, block.type, term)
		if !found {
			return ""
		}
		base := describe_term(v, block.pointer, depth - 1)
		return strings.concatenate({base, steps if steps != "" else "^"}) if base != "?" else ""
	}
	for chunk in v.chunks {
		if text := in_block(v, chunk, term, depth); text != "" {
			return text
		}
	}
	#reverse for chunk in v.lost {
		if text := in_block(v, chunk, term, depth); text != "" {
			return text
		}
	}
	return "?"
}

path_text :: proc(path: Path) -> string {
	b := strings.builder_make()
	strings.write_string(&b, path.name)
	for step in path.steps {
		if step != "^" {
			strings.write_string(&b, ".")
		}
		strings.write_string(&b, step)
	}
	return strings.to_string(b)
}

assertion_text :: proc(assertion: ^Assertion) -> string {
	list :: proc(values: []Path) -> string {
		texts := make([]string, len(values))
		for value, i in values {
			texts[i] = path_text(value)
		}
		return strings.join(texts, ", ")
	}

	values := assertion.values
	switch assertion.kind {
	case .Owns:
		return fmt.aprintf("owns %s from %s", path_text(values[0]), path_text(values[1]))
	case .In:
		return fmt.aprintf("%s in %s", path_text(values[0]), path_text(values[1]))
	case .Live:
		return fmt.aprintf("live %s", path_text(values[0]))
	case .Equal:
		return fmt.aprintf("%s == %s", path_text(values[0]), path_text(values[1]))
	case .Not_Equal:
		return fmt.aprintf("%s != %s", path_text(values[0]), path_text(values[1]))
	case .Arena:
		return fmt.aprintf("arena(%s)", list(values))
	case .Predicate:
		return fmt.aprintf("%s(%s)", assertion.predicate_name, list(values))
	case .And, .Or:
		texts := make([]string, len(assertion.parts))
		for part, i in assertion.parts {
			texts[i] = assertion_text(part)
			if part.kind == .And || part.kind == .Or {
				texts[i] = strings.concatenate({"(", texts[i], ")"})
			}
		}
		return strings.join(texts, " and " if assertion.kind == .And else " or ")
	}
	return ""
}
