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
	id:        int, // not for `Shared`
	pos:       tokenizer.Pos, // where it was obtained
	pointer:   Term, // of a block or shared memory
	allocator: Term, // not for predicates, for shared memory it can be a region, see `is_region`

	// block
	is_unnamed: bool, // `owns` had no `from`, so the block could be from any allocator
	type:      string, // of `value`, see `memory_type`
	value:     Value,

	// predicate
	predicate: ^Predicate,
	args:      []Value,
}

// The allocator of an owned block whose ownership was given away by `owns` without `from`. Whoever has it can't free the
// block, so when the ownership returns, the allocator is still the same.
Origin :: struct {
	pointer:   Term,
	allocator: Term,
}

Lost_Chunk :: struct {
	using chunk: Chunk,
	lost_pos:    tokenizer.Pos,
	reason:      string,
}

// Where memory reachable from a value is. Static data are left out.
Reach :: struct {
	chunks:     []int, // `id` of owned ones
	allocators: []Term, // of shared memory, regions of parameters too
}

// A procedure returned a pointer to memory which is reachable from its arguments, or a loop goes through memory reachable
// from a `Loop_Source`. The memory is `Shared` and `region` stands for its allocator. It's borrowed only until something
// is lost from `reach`, or until a pointer in an owned block from there changes, because then other memory could be read
// through the borrowed pointer.
Loan :: struct {
	region:      Term,
	using reach: Reach,
}

Local :: struct {
	entity:    int,
	value:     Value, // unless its address is used, then the value is in a block
	pointer:   Term, // of the block, otherwise `OPAQUE`
	has_ended: bool, // the block doesn't exist anymore
}

Global :: struct {
	entity:  int,
	pointer: Term,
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
	stack:      Term, // likewise, for local variables
	forever:    Term, // likewise, for global variables and everything reachable from them
	globals:    [dynamic]Global, // already used ones
	live:       Term, // likewise, for memory which the caller only keeps live during the call
	places:     []Live_Place, // live parameters of the procedure
	regions:    []Term, // likewise, stand for their allocators, memory from all of them is `live`
	loans:      [dynamic]Loan,
	origins:    [dynamic]Origin,
	last_id:    int, // of chunks
	pos:        tokenizer.Pos, // of the current statement
	unfoldings: int, // since the last statement or contract
	nesting:    int, // indentation of the trace
	called:     ^Procedure, // the last one, for the trace
	results:    []Value, // of `called`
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
	callee:  ^Procedure, // nil when it's an assertion of the verified procedure
	loan:    int, // the first one of those with `reach` of live arguments of `callee`
	sources: []Loop_Source, // for invariants
	purpose: string, // for messages, it says what the assertion is for
}

// `x` in invariants `live p from x`. It means the value from before the loop.
Loop_Source :: struct {
	path:    Path,
	value:   Value,
	region:  Term, // `x` and everything reachable from it is there
	is_loan: bool,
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
	clone.loans = slice.clone_to_dynamic(state.loans[:])
	clone.origins = slice.clone_to_dynamic(state.origins[:])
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
	was_traced := v.is_output_traced
	v.steps = make([dynamic]Step)
	v.is_output_traced = false // these paths aren't a part of the proof
	defer {
		v.state, v.steps, v.solver.symbols = saved_state, saved_steps, saved_symbols
		v.is_output_traced = was_traced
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
	trace(v, "%v: %s", kind, fmt.tprintf(format, ..args))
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
		append(&v.steps, Step{answer = ask(v, goal) == .Proved})
	}
	v.step += 1
	return v.steps[v.step - 1].answer
}

assume :: proc(v: ^Verifier, fact: Term) {
	if fact != TRUE {
		append(&v.facts, fact)
	}
}

// Splits the path when both answers are possible. `description` is for the trace, when the condition isn't in the code.
decide :: proc(v: ^Verifier, condition: Term, description := "") -> bool {
	if condition == TRUE || condition == FALSE {
		return condition == TRUE
	}
	negated := make_not(v.solver, condition)
	is_new := v.step == len(v.steps)
	if is_new {
		step := Step{answer = true}
		if ask(v, condition) != .Proved {
			step.answer = ask(v, negated) != .Proved
			step.is_split = step.answer
		}
		append(&v.steps, step)
	}
	v.step += 1
	answer := v.steps[v.step - 1].answer
	assume(v, condition if answer else negated)
	if is_tracing(v) && (v.steps[v.step - 1].is_split || !is_new) {
		v.names = name_terms(v)
		text, opposite := term_text(v, condition), term_text(v, negated)
		if description != "" {
			text, opposite = description, strings.concatenate({"not: ", description})
		}
		v.names = nil
		if is_new {
			trace(v, "split: %s, later paths continue from here with the opposite", text)
		} else { // previous paths were the same up to here
			trace(v, "path %d, it continues from a split with the opposite: %s", v.path_count, opposite, is_heading = true)
			trace(v, "%s", code_at(v, v.pos), is_heading = true)
			trace_state(v)
		}
	}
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

// Whether pointers, allocators and values of unknown types are the same.
proves_same_pointers :: proc(v: ^Verifier, a, b: Value, type: string) -> bool {
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Boolean, .Number, .Enum:
		return true
	case .Struct:
		fields := struct_fields(v.p, type)
		if len(a.fields) != len(fields) || len(b.fields) != len(fields) {
			return false
		}
		for field, i in fields {
			proves_same_pointers(v, a.fields[i], b.fields[i], field.type) or_return
		}
		return true
	}
	return proves_same(v, a, b)
}

add_block :: proc(v: ^Verifier, block: Chunk) {
	assume(v, make_not(v.solver, is_null(v, block.pointer)))
	for chunk in v.chunks {
		if chunk.kind == .Block {
			assume(v, make_not(v.solver, make_equal(v.solver, chunk.pointer, block.pointer)))
		}
	}
	add_chunk(v, block)
}

add_chunk :: proc(v: ^Verifier, chunk: Chunk) {
	v.last_id += 1
	append(&v.chunks, chunk)
	v.chunks[len(v.chunks) - 1].id = v.last_id
	trace_chunk(v, "+", chunk)
}

lose_chunk :: proc(v: ^Verifier, index: int, reason: string) {
	chunk := v.chunks[index]
	end_loans(v, chunk, reason) // first, because messages prefer what was lost last
	append(&v.lost, Lost_Chunk{chunk, v.pos, reason})
	trace_chunk(v, "-", chunk, reason)
	ordered_remove(&v.chunks, index)
}

// Ends all loans of memory from the owned chunk.
end_loans :: proc(v: ^Verifier, chunk: Chunk, reason: string) {
	for i := 0; i < len(v.loans); {
		if slice.contains(v.loans[i].chunks, chunk.id) {
			end_loan(v, i, fmt.aprintf("%s, it was borrowed from `%s`", reason, describe_chunk(v, chunk)))
		} else {
			i += 1
		}
	}
}

end_loan :: proc(v: ^Verifier, index: int, reason: string) {
	region := v.loans[index].region
	ordered_remove(&v.loans, index)
	for i := 0; i < len(v.shared); {
		if v.shared[i].allocator != region {
			i += 1
			continue
		}
		append(&v.lost, Lost_Chunk{v.shared[i], v.pos, reason})
		trace_chunk(v, "-", v.shared[i], reason)
		ordered_remove(&v.shared, i)
	}
}

find_loan :: proc(v: ^Verifier, region: Term) -> int {
	for loan, i in v.loans {
		if loan.region == region {
			return i
		}
	}
	return -1
}

// Whether it stands for an allocator of live or borrowed memory. No pointers can be stored there.
is_region :: proc(v: ^Verifier, allocator: Term) -> bool {
	return allocator == v.live || slice.contains(v.regions, allocator) || find_loan(v, allocator) >= 0
}

reach_of :: proc(v: ^Verifier, allocator: Term) -> Reach {
	if allocator == v.static {
		return {}
	}
	if index := find_loan(v, allocator); index >= 0 {
		return v.loans[index].reach
	}
	return {allocators = slice.clone([]Term{allocator})}
}

join_reach :: proc(a, b: Reach) -> Reach {
	chunks, allocators := slice.clone_to_dynamic(a.chunks), slice.clone_to_dynamic(a.allocators)
	for id in b.chunks {
		if !slice.contains(chunks[:], id) {
			append(&chunks, id)
		}
	}
	for allocator in b.allocators {
		if !slice.contains(allocators[:], allocator) {
			append(&allocators, allocator)
		}
	}
	return {chunks[:], allocators[:]}
}

// Returns an allocator for `Shared` memory which is somewhere in `reach`.
region_of :: proc(v: ^Verifier, reach: Reach) -> Term {
	if len(reach.chunks) == 0 && len(reach.allocators) < 2 {
		return reach.allocators[0] if len(reach.allocators) == 1 else v.static
	}
	region := make_symbol(v.solver, .Int)
	append(&v.loans, Loan{region, reach})
	return region
}

// Whether shared memory from `inner` is also from `outer`.
is_part_of :: proc(v: ^Verifier, inner, outer: Term) -> bool {
	if inner == outer || inner == v.static {
		return true
	}
	if !is_region(v, inner) && !is_region(v, outer) {
		return proves(v, make_equal(v.solver, inner, outer))
	}
	inner_reach, outer_reach := reach_of(v, inner), reach_of(v, outer)
	for id in inner_reach.chunks {
		if !slice.contains(outer_reach.chunks, id) {
			return false
		}
	}
	allocators: for allocator in inner_reach.allocators {
		is_param := slice.contains(v.regions, allocator)
		for other in outer_reach.allocators {
			if allocator == other || is_param && other == v.live {
				continue allocators
			}
			if !is_region(v, allocator) && !is_region(v, other) && proves(v, make_equal(v.solver, allocator, other)) {
				continue allocators
			}
		}
		return false
	}
	return true
}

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

// Numbers in owned blocks could have been changed through a borrowed pointer.
forget_borrowed_numbers :: proc(v: ^Verifier, reach: Reach) {
	for chunks in ([][]Chunk{v.chunks[:], v.hidden[:]}) {
		for &chunk in chunks {
			if chunk.kind == .Block && slice.contains(reach.chunks, chunk.id) {
				chunk.value = forget_numbers(v, chunk.value, chunk.type)
			}
		}
	}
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

// Whether the predicate, or another one which it uses, contains `owns` without `from`.
owns_unnamed :: proc(predicate: ^Predicate) -> bool {
	search :: proc(visited: ^[dynamic]^Predicate, assertion: ^Assertion) -> bool {
		for part in assertion.parts {
			if search(visited, part) {
				return true
			}
		}
		if assertion.kind == .Predicate && !slice.contains(visited[:], assertion.predicate) {
			append(visited, assertion.predicate)
			return search(visited, assertion.predicate.body)
		}
		return assertion.kind == .Owns && len(assertion.values) == 1
	}
	visited: [dynamic]^Predicate
	return search(&visited, predicate.body)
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
		name := describe_term(v, allocator)
		text := "its unknown allocator" if name == "?" else strings.concatenate({"`", name, "`"})
		return false, fmt.aprintf("%s, %s may be the same arena as `%s`", reason, text, describe_term(v, v.given[0]))
	}

	if len(v.given) == 0 {
		return
	}
	v.unfoldings = 0
	for chunks in ([]^[dynamic]Chunk{&v.chunks, &v.shared}) {
		for i := 0; i < len(chunks); {
			chunk := chunks[i]
			ok, full_reason := true, ""
			#partial switch chunk.kind {
			case .Block:
				ok, full_reason = is_live(v, chunk.allocator, reason)
			case .Shared:
				if find_loan(v, chunk.allocator) < 0 {
					ok, full_reason = is_live(v, chunk.allocator, reason)
				}
			case .Predicate:
				if owns_unnamed(chunk.predicate) { // the blocks must be checked one by one
					if unfold(v, i) || len(chunks) == i || chunks[i].id != chunk.id {
						continue
					}
					ok, full_reason = false, fmt.aprintf("%s, some of its memory may be from the same arena", reason)
				}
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
			if chunk.kind != .Shared {
				end_loans(v, chunk, full_reason)
			}
			append(&v.lost, Lost_Chunk{chunk, v.pos, full_reason})
			trace_chunk(v, "-", chunk, full_reason)
			ordered_remove(chunks, i)
		}
	}
	for i := 0; i < len(v.origins); {
		if ok, _ := is_live(v, v.origins[i].allocator, reason); ok {
			i += 1
		} else {
			unordered_remove(&v.origins, i)
		}
	}
	loans: for i := 0; i < len(v.loans); {
		for allocator in v.loans[i].allocators {
			if ok, full_reason := is_live(v, allocator, reason); !ok {
				end_loan(v, i, full_reason)
				continue loans
			}
		}
		i += 1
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
		if allocator == OPAQUE || is_part_of(v, chunk.allocator, allocator) {
			return i
		}
	}
	return -1
}

// Pointers in the value are `in allocator`.
add_shared :: proc(v: ^Verifier, value: Value, type: string, allocator: Term, pos: tokenizer.Pos) {
	allocator := allocator
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Pointer, .String, .Slice:
		pointer := data_pointer(value)
		if pointer == OPAQUE {
			return
		}
		if kind == .String && allocator == v.forever {
			allocator = v.static // strings can't be changed
		}
		for chunk in v.shared {
			if chunk.pointer == pointer && chunk.allocator == allocator {
				return
			}
		}
		append(&v.shared, Chunk{kind = .Shared, pos = pos, pointer = pointer, allocator = allocator})
		trace_chunk(v, "+", v.shared[len(v.shared) - 1])
	case .Struct:
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				add_shared(v, value.fields[i], field.type, allocator, pos)
			}
		}
	}
}

// Checks that all pointers in the value are `in allocator`. Owned blocks are moved there for good, together with everything
// they point to. It never happens for regions, because no block is from them. `purpose` is for messages.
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
Live_Place :: struct {
	param: int,
	steps: []string, // names of fields
	name:  string,
	type:  string,
}

Live_Visited :: struct {
	loan:       int, // visited memory is added to its `reach`
	pointers:   [dynamic]Term,
	predicates: [dynamic]^Predicate, // unfolded ones
}

live_places :: proc(p: ^Program, procedure: ^Procedure) -> []Live_Place {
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
	collect_live :: proc(p: ^Program, live: ^[dynamic]Live_Place, mentioned: []Path, candidate: Live_Place) {
		for path in mentioned {
			if is_place_in(candidate, path) {
				return
			}
		}
		_, kind := resolve_type(p, candidate.type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
		case .Pointer, .String, .Slice, .Unknown:
			append(live, candidate)
		case .Struct:
			for field in struct_fields(p, candidate.type) {
				steps := slice.clone_to_dynamic(candidate.steps)
				append(&steps, field.name)
				name := strings.concatenate({candidate.name, ".", field.name})
				collect_live(p, live, mentioned, {candidate.param, steps[:], name, field.type})
			}
		}
	}

	mentioned: [dynamic]Path
	if procedure.proof != nil {
		for contract in procedure.proof.contracts {
			if contract.kind != .Ensures {
				collect_mentioned(p, &mentioned, contract.assertion)
			}
		}
	}
	live: [dynamic]Live_Place
	for param, i in procedure.params {
		collect_live(p, &live, mentioned[:], {param = i, name = param.name, type = param.type})
	}
	return live[:]
}

// Whether the path refers to the place or to a structure which contains it.
is_place_in :: proc(place: Live_Place, path: Path) -> bool {
	return path.root == .Param && path.index == place.param && slice.has_prefix(place.steps, path.steps)
}

// Whether `ensures` say that a result can be from the live parameter.
returns_from :: proc(assertion: ^Assertion, place: Live_Place) -> bool {
	for part in assertion.parts {
		if returns_from(part, place) {
			return true
		}
	}
	return assertion.kind == .Live && (len(assertion.values) == 1 || is_place_in(place, assertion.values[1]))
}

live_value :: proc(v: ^Verifier, procedure: ^Procedure, args: []Value, place: Live_Place) -> Value {
	value, type := args[place.param], procedure.params[place.param].type
	for step in place.steps {
		value = field_value(v, value, type, step)
		type, _ = field_type(v.p, type, step)
	}
	return value
}

// Checks that all memory reachable from the value is live. It must be called when only memory which the callee can't
// free is left. The callee can change numbers there, so they are forgotten in owned blocks. `purpose` is for messages.
check_live :: proc(
	v: ^Verifier, visited: ^Live_Visited, value: Value, type: string, pos: tokenizer.Pos, purpose: string,
) -> (ok: bool) {
	add_shared_reach :: proc(v: ^Verifier, visited: ^Live_Visited, pointer: Term) -> bool {
		index := find_shared(v, pointer)
		if index < 0 {
			return false
		}
		reach := reach_of(v, v.shared[index].allocator)
		forget_borrowed_numbers(v, reach)
		loan := &v.loans[visited.loan]
		loan.reach = join_reach(loan.reach, reach)
		return true
	}
	add_owned_reach :: proc(v: ^Verifier, visited: ^Live_Visited, chunk: Chunk) {
		loan := &v.loans[visited.loan]
		loan.reach = join_reach(loan.reach, {chunks = {chunk.id}})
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
		if slice.contains(visited.pointers[:], pointer) || proves_no_memory(v, value) {
			return true
		}
		if add_shared_reach(v, visited, pointer) {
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
					add_owned_reach(v, visited, chunk)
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
			if proves_no_memory(v, value) || add_shared_reach(v, visited, pointer) {
				return true
			}
			fail(v, pos, "%s, but `%s` isn't proved to be in live memory%s", purpose, describe_term(v, pointer),
			     explain_missing(v, .Block, pointer))
			return
		}
		append(&visited.pointers, pointer)
		add_owned_reach(v, visited, v.chunks[index])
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

// Checks the same as `check_live` and returns where the memory is.
value_reach :: proc(
	v: ^Verifier, value: Value, type: string, pos: tokenizer.Pos, purpose: string,
) -> (reach: Reach, ok: bool) {
	index := len(v.loans)
	append(&v.loans, Loan{region = OPAQUE})
	visited := Live_Visited{loan = index}
	check_live(v, &visited, value, type, pos, purpose) or_return
	reach = v.loans[index].reach
	ordered_remove(&v.loans, index)
	return reach, true
}

// Adds sources of all `live p from x` in the invariant. It must be called before the invariants are consumed.
add_loop_sources :: proc(
	v: ^Verifier, scope: ^Scope, sources: ^[dynamic]Loop_Source, invariant: ^Assertion,
) -> (ok: bool) {
	for part in invariant.parts {
		add_loop_sources(v, scope, sources, part) or_return
	}
	if invariant.kind != .Live || len(invariant.values) < 2 {
		return true
	}
	path := invariant.values[1]
	for source in sources {
		if is_same_path(source.path, path) {
			return true
		}
	}
	value := eval_path(v, scope, path) or_return
	type := path.types[len(path.steps)]
	purpose := fmt.aprintf("invariant `%s` needs live memory in `%s` and everything reachable from it",
	                       assertion_text(invariant), path_text(path))
	reach := value_reach(v, value, type, v.pos, purpose) or_return
	for place, i in v.places {
		if is_place_in(place, path) { // even when it's known to be `nil`
			reach = join_reach(reach, reach_of(v, v.regions[i]))
		}
	}
	region := region_of(v, reach)
	add_shared(v, value, type, region, v.pos)
	append(sources, Loop_Source{path, value, region, find_loan(v, region) >= 0})
	return true
}

// Checks that no invariant took memory from the source.
check_loop_source :: proc(v: ^Verifier, source: Loop_Source) -> (ok: bool) {
	if source.is_loan && find_loan(v, source.region) < 0 {
		fail(v, v.pos, "invariants own memory reachable from `%s`, so nothing can be `live` from there%s",
		     path_text(source.path), explain_missing(v, .Block, data_pointer(source.value)))
		return
	}
	return true
}

is_same_path :: proc(a, b: Path) -> bool {
	return a.root == b.root && a.index == b.index && slice.equal(a.steps, b.steps)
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
		local := find_local(v, path.index)
		value = local.value
		if local.pointer == OPAQUE {
			break
		}
		index := find_variable(v, local)
		if index >= 0 {
			value = v.chunks[index].value
			break
		}
		is_owned := false
		for block in scope.owned {
			if !is_owned && proves(v, make_equal(v.solver, block.pointer, local.pointer)) {
				value, is_owned = block.value, true
			}
		}
		if !is_owned {
			fail(v, v.pos, "`%s` can't be read in `%s`, because its memory isn't owned%s", path.name, path_text(path),
			     explain_missing(v, .Block, local.pointer))
			return
		}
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

// Where the memory can be, if `live p from x` holds.
live_reach :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (reach: Reach) {
	has_source := len(assertion.values) > 1
	if scope.callee == nil && !has_source {
		return reach_of(v, v.live)
	}
	places := live_places(v.p, scope.callee) if scope.callee != nil else v.places
	for place, i in places {
		if !has_source || is_place_in(place, assertion.values[1]) {
			reach = join_reach(reach, v.loans[scope.loan + i].reach if scope.callee != nil else reach_of(v, v.regions[i]))
		}
	}
	return
}

// Evaluates `owns`, `in` or `live`. The chunk has no `value`, it's returned separately. For `live` it can add a loan.
eval_memory :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (chunk: Chunk, value: Value, ok: bool) {
	path := assertion.values[0]
	value = eval_path(v, scope, path) or_return
	allocator: Term
	if assertion.kind == .Live {
		allocator = OPAQUE
		for source in scope.sources {
			if len(assertion.values) > 1 && is_same_path(source.path, assertion.values[1]) {
				allocator = source.region
			}
		}
		if allocator == OPAQUE {
			allocator = region_of(v, live_reach(v, scope, assertion))
		}
	} else if len(assertion.values) == 1 {
		allocator = make_symbol(v.solver, .Int)
	} else {
		allocator = (eval_path(v, scope, assertion.values[1]) or_return).term
	}
	chunk = {
		kind      = .Block if assertion.kind == .Owns else .Shared,
		pos       = v.pos,
		pointer   = data_pointer(value),
		allocator = allocator,
		type      = memory_type(v.p, path.types[len(path.steps)]),
	}
	chunk.is_unnamed = assertion.kind == .Owns && len(assertion.values) == 1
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
		if block.is_unnamed {
			for local in v.locals {
				is_in_memory := local.pointer != OPAQUE && !local.has_ended
				if is_in_memory && proves(v, make_equal(v.solver, local.pointer, block.pointer)) {
					block.allocator, block.is_unnamed = v.stack, false
					break
				}
			}
		}
		if block.is_unnamed {
			for origin, i in v.origins {
				if proves(v, make_equal(v.solver, origin.pointer, block.pointer)) {
					block.allocator, block.is_unnamed = origin.allocator, false
					unordered_remove(&v.origins, i)
					break
				}
			}
		}
		add_block(v, block)
		append(&scope.owned, block)
	case .Predicate:
		add_chunk(v, eval_predicate(v, scope, assertion) or_return)
	case .In, .Live:
		shared, _ := eval_memory(v, scope, assertion) or_return
		if shared.pointer != make_integer(v.solver, 0) {
			append(&v.shared, shared)
			trace_chunk(v, "+", shared)
		}
	case .Arena:
		arena := eval_arena(v, scope, assertion) or_return
		for other in usable_allocators(v) {
			assume(v, make_not(v.solver, make_equal(v.solver, other, arena.allocator)))
		}
		add_chunk(v, arena)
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
		if wanted.is_unnamed {
			if !block.is_unnamed && block.allocator != v.stack {
				append(&v.origins, Origin{block.pointer, block.allocator})
			}
		} else if !proves(v, make_equal(v.solver, block.allocator, wanted.allocator)) {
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
		loan_count := len(v.loans)
		wanted, value := eval_memory(v, scope, assertion) or_return
		for source in scope.sources {
			if source.region == wanted.allocator {
				check_loop_source(v, source) or_return
			}
		}
		path := assertion.values[0]
		type := path.types[len(path.steps)]
		is_borrowed := assertion.kind == .Live && len(reach_of(v, wanted.allocator).chunks) > 0
		if is_borrowed && !proves_no_memory(v, value) && find_shared(v, wanted.pointer, wanted.allocator) < 0 {
			// It may point to owned memory from which the loop borrows.
			reach := value_reach(v, value, type, v.pos, scope.purpose) or_return
			if !is_part_of(v, region_of(v, reach), wanted.allocator) {
				fail(v, v.pos, "%s, but `%s` isn't proved%s", scope.purpose, assertion_text(assertion),
				     explain_missing(v, .Block, wanted.pointer))
				return
			}
		} else if !is_borrowed {
			check_shared(v, value, type, wanted.allocator, v.pos, scope.purpose) or_return
		}
		if assertion.kind == .Live && len(v.loans) > loan_count {
			resize(&v.loans, loan_count) // it was needed only for the check
		}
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
	trace_chunk(v, "unfold", chunk)
	v.nesting += 1
	defer v.nesting -= 1
	ordered_remove(&v.chunks, index)
	scope := Scope{params = chunk.args}
	first, first_shared := len(v.chunks), len(v.shared)
	produce(v, &scope, chunk.predicate.body) or_return
	unfolded: Reach
	for &added in v.chunks[first:] {
		added.pos = chunk.pos
		unfolded = join_reach(unfolded, {chunks = {added.id}})
	}
	for &added in v.shared[first_shared:] {
		added.pos = chunk.pos
		unfolded = join_reach(unfolded, reach_of(v, added.allocator))
	}
	for &loan in v.loans {
		if slice.contains(loan.chunks, chunk.id) {
			loan.reach = join_reach(loan.reach, unfolded)
			lost, _ := slice.linear_search(loan.chunks, chunk.id)
			loan.chunks = slice.concatenate([][]int{loan.chunks[:lost], loan.chunks[lost + 1:]})
		}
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
		name := describe_term(v, chunk.pointer)
		is_global := chunk.allocator == v.forever && strings.has_prefix(name, "&")
		if chunk.allocator != v.static && !is_global && name != "?" && name != "nil" {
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
		if chunk.is_unnamed || chunk.allocator == v.stack {
			return fmt.aprintf("owns %s", describe_term(v, chunk.pointer))
		}
		return fmt.aprintf("owns %s from %s", describe_term(v, chunk.pointer), describe_term(v, chunk.allocator))
	case .Shared:
		pointer := describe_term(v, chunk.pointer)
		if chunk.allocator == v.static || is_region(v, chunk.allocator) {
			index, is_param := slice.linear_search(v.regions, chunk.allocator)
			if is_param && chunk.allocator != v.live {
				return fmt.aprintf("live %s from %s", pointer, v.places[index].name)
			}
			return fmt.aprintf("live %s", pointer)
		}
		if chunk.allocator == v.forever {
			return fmt.aprintf("%s is never freed", pointer)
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
	if v.names != nil {
		if term != OPAQUE && v.solver.terms[term].kind == .Constant {
			return term_text(v, term)
		}
		name, is_known := v.names[term]
		return name.text if is_known else "?" if term == OPAQUE else fmt.aprintf("t%d", int(term))
	}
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
	for local in v.locals {
		if local.pointer == term {
			return strings.concatenate({"&", v.p.semantics.entities[local.entity].name})
		}
	}
	for global in v.globals {
		if global.pointer == term {
			return strings.concatenate({"&", v.p.semantics.entities[global.entity].name})
		}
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
		if strings.has_prefix(base, "&") {
			return strings.concatenate({base[1:], steps})
		}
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
		if len(values) == 1 {
			return fmt.aprintf("owns %s", path_text(values[0]))
		}
		return fmt.aprintf("owns %s from %s", path_text(values[0]), path_text(values[1]))
	case .In:
		return fmt.aprintf("%s in %s", path_text(values[0]), path_text(values[1]))
	case .Live:
		if len(values) > 1 {
			return fmt.aprintf("live %s from %s", path_text(values[0]), path_text(values[1]))
		}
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
