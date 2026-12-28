package odin_prove

import "core:fmt"
import "core:odin/tokenizer"
import "core:strings"

// A body is executed symbolically, one path at a time and always from the beginning. Conditions which can't be decided
// split the path. Procedures with the result `ok` return false when the path ended: an error was reported, the program
// crashed, or there is nothing more to verify on it.

OPAQUE :: Term(-1)

// `term` is used for booleans, numbers, enumerations, allocators and pointers. Structures have `fields` instead.
// Nothing is known about other values and their `term` is `OPAQUE`.
Value :: struct {
	term:   Term,
	fields: []Value, // never changed in place
}

Chunk_Kind :: enum {
	Block,
	Predicate,
}

// Owned memory.
Chunk :: struct {
	kind:      Chunk_Kind,
	pos:       tokenizer.Pos, // where it was obtained

	// block
	pointer:   Term,
	allocator: Term,
	type:      string, // of `value`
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
	chunks:     [dynamic]Chunk,
	hidden:     [dynamic]Chunk, // owned outside of the loops being executed
	lost:       [dynamic]Lost_Chunk, // only for messages
	params:     []Value,
	allocators: [dynamic]Term, // those which can be used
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

// Several paths can lead to the same error.
add_diagnostic :: proc(v: ^Verifier, kind: Diagnostic_Kind, pos: tokenizer.Pos, format: string, args: ..any) {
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
	case .String, .Slice, .Unknown:
	}
	return {term = OPAQUE}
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

eval_path :: proc(v: ^Verifier, scope: ^Scope, path: Path) -> (value: Value, ok: bool) {
	switch path.root {
	case .Unbound:
		unreachable()
	case .Nil:
		value.term = make_integer(v.solver, 0)
	case .Empty_String:
		value.term = OPAQUE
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
	if a.term == OPAQUE || b.term == OPAQUE {
		stop_unsupported(v, assertion.pos, "comparison of strings and slices in `%s`", assertion_text(assertion))
		return
	}
	condition = make_equal(v.solver, a.term, b.term)
	return make_not(v.solver, condition) if assertion.kind == .Not_Equal else condition, true
}

eval_owns :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (block: Chunk, ok: bool) {
	path := assertion.values[0]
	pointer := eval_path(v, scope, path) or_return
	allocator := eval_path(v, scope, assertion.values[1]) or_return
	type := pointed_type(v.p, path.types[len(path.steps)])
	if type == "" || pointer.term == OPAQUE || allocator.term == OPAQUE {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return {kind = .Block, pos = v.pos, pointer = pointer.term, allocator = allocator.term, type = type}, true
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
		block := eval_owns(v, scope, assertion) or_return
		block.value = make_value(v, block.type)
		add_block(v, block)
		append(&scope.owned, block)
	case .Predicate:
		append(&v.chunks, eval_predicate(v, scope, assertion) or_return)
	case .In, .Arena:
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return true
}

// Checks that the assertion holds and removes memory which it owns.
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
		wanted := eval_owns(v, scope, assertion) or_return
		index := find_block(v, wanted.pointer, wanted.type)
		if index < 0 {
			fail(v, v.pos, "%s, but `%s` isn't proved%s", scope.purpose, describe_chunk(v, wanted),
			     explain_missing(v, wanted.pointer))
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
			lose_chunk(v, i, scope.purpose)
			return true
		}
		inner := Scope{params = wanted.args, purpose = scope.purpose}
		return consume(v, &inner, wanted.predicate.body)
	case .In, .Arena:
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return true
}

// Pointers which the predicate may own, except for those read from its memory.
owned_pointers :: proc(predicate: ^Predicate, args: []Value) -> []Term {
	collect :: proc(pointers: ^[dynamic]Term, assertion: ^Assertion, args: []Value, depth: int) {
		#partial switch assertion.kind {
		case .And, .Or:
			for part in assertion.parts {
				collect(pointers, part, args, depth)
			}
		case .Owns:
			path := assertion.values[0]
			if path.root == .Param && len(path.steps) == 0 && args[path.index].term != OPAQUE {
				append(pointers, args[path.index].term)
			}
		case .Predicate:
			if depth == 0 {
				return // predicates can use each other forever
			}
			inner_args := make([]Value, len(assertion.values))
			for path, i in assertion.values {
				is_arg := path.root == .Param && len(path.steps) == 0
				inner_args[i] = args[path.index] if is_arg else Value{term = OPAQUE}
			}
			collect(pointers, assertion.predicate.body, inner_args, depth - 1)
		}
	}
	pointers: [dynamic]Term
	collect(&pointers, predicate.body, args, 4)
	return pointers[:]
}

// Returns an index to `chunks`, -1 when the block isn't owned. Unfolds predicates. With an empty `type` it finds blocks
// of all types.
find_block :: proc(v: ^Verifier, pointer: Term, type: string) -> int {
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
			for owned in owned_pointers(chunk.predicate, chunk.args) {
				if !proves(v, make_equal(v.solver, owned, pointer)) {
					continue
				}
				if v.unfoldings == MAX_UNFOLDINGS {
					return -1
				}
				v.unfoldings += 1
				ordered_remove(&v.chunks, i)
				scope := Scope{params = chunk.args}
				first := len(v.chunks)
				if !produce(v, &scope, chunk.predicate.body) {
					return -1
				}
				for &added in v.chunks[first:] {
					added.pos = chunk.pos
				}
				continue search
			}
		}

		// It may still be one of several known pointers, try them one by one.
		for chunk in v.chunks {
			if chunk.kind == .Block {
				if is_type(v, chunk, type) && decide(v, make_equal(v.solver, chunk.pointer, pointer)) {
					continue search
				}
				continue
			}
			for owned in owned_pointers(chunk.predicate, chunk.args) {
				if decide(v, make_equal(v.solver, owned, pointer)) {
					continue search
				}
			}
		}
		break
	}
	return -1
}

// Says what happened to the block and what is owned instead.
explain_missing :: proc(v: ^Verifier, pointer: Term) -> string {
	owns :: proc(v: ^Verifier, chunk: Chunk, pointer: Term) -> bool {
		if chunk.kind == .Block {
			return proves(v, make_equal(v.solver, chunk.pointer, pointer))
		}
		for owned in owned_pointers(chunk.predicate, chunk.args) {
			if proves(v, make_equal(v.solver, owned, pointer)) {
				return true
			}
		}
		return false
	}

	b := strings.builder_make()
	is_explained := false
	#reverse for lost in v.lost {
		if owns(v, lost.chunk, pointer) {
			fmt.sbprintf(&b, "\n\tlost at %d:%d: %s", lost.lost_pos.line, lost.lost_pos.column, lost.reason)
			is_explained = true
			break
		}
	}
	if !is_explained {
		for chunk in v.hidden {
			if owns(v, chunk, pointer) {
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
	return strings.to_string(b)
}

describe_chunk :: proc(v: ^Verifier, chunk: Chunk) -> string {
	if chunk.kind == .Block {
		return fmt.aprintf("owns %s from %s", describe_term(v, chunk.pointer), describe_term(v, chunk.allocator))
	}
	args := make([]string, len(chunk.args))
	for arg, i in chunk.args {
		args[i] = describe_term(v, arg.term)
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
	#reverse for local in v.locals {
		if local.value.term == term {
			return v.p.semantics.entities[local.entity].name
		}
	}
	in_block :: proc(v: ^Verifier, block: Chunk, term: Term, depth: int) -> string {
		if block.kind != .Block {
			return ""
		}
		step := "^" if block.value.term == term else ""
		for field, i in struct_fields(v.p, block.type) {
			if i < len(block.value.fields) && block.value.fields[i].term == term {
				step = strings.concatenate({".", field.name})
			}
		}
		if step == "" {
			return ""
		}
		base := describe_term(v, block.pointer, depth - 1)
		return strings.concatenate({base, step}) if base != "?" else ""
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
