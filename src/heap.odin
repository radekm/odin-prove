package odin_prove

import "core:fmt"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

// A body is executed symbolically, one path at a time and always from the beginning. Conditions which can't be decided
// split the path. Procedures with the result `ok` return false when the path ended: an error was reported, the program
// crashed, or there is nothing more to verify on it.

OPAQUE :: Term(-1)
ARRAY :: Term(-2) // `term` of arrays

// `term` is used for booleans, numbers, enumerations, allocators and pointers. Structures have `fields` instead,
// strings and slices have two: a pointer and a length, dynamic arrays have `DYNAMIC_FIELDS`. Nothing is known about
// other values and their `term` is `OPAQUE`.
//
// Values of elements of arrays aren't tracked. Each pointer in an element of an array is `nil`, refers to static data, or
// it's the same as in one of `fields`. When these can be any pointers, `fields` have a value made of new symbols.
// Everything proved about it holds for all elements, so nothing may be assumed about these symbols, and reading an element
// must return other ones.
Value :: struct {
	term:   Term,
	fields: []Value, // never changed in place
	array:  int, // for fixed arrays with tracked elements, the same number means the same elements, see `array_chunk`
}

// A pointer, a length, a capacity and an allocator. Values with the same pointer have the same capacity and allocator too,
// but their lengths can differ. Before the first allocation the pointer is `nil` and the allocator can be missing, which is
// written as zero. It's set to `context.allocator` when the array grows.
DYNAMIC_FIELDS :: 4

Chunk_Kind :: enum {
	Block,
	Arena,
	Predicate,
	Shared, // `pointer in allocator`, unlike the others it isn't owned
	Elements, // `elements` and `ranges` of a fixed array, its memory is owned separately or it isn't in memory
}

Chunk :: struct {
	kind:      Chunk_Kind,
	id:        int, // not for `Shared`
	pos:       tokenizer.Pos, // where it was obtained
	pointer:   Term, // of a block or shared memory
	allocator: Term, // not for predicates, for shared memory it can be a region, see `is_region`

	// block, memory of a dynamic array can be `nil`
	is_field:   bool, // it was taken out of a larger block, which has the same allocator, so it can't be freed
	is_unnamed: bool, // `owns` had no `from`, so the block could be from any allocator
	type:      string, // of `value`, see `memory_type`
	value:     Value,
	split:     []int, // fields which were taken out, they are in their own blocks or lost
	parts:     []Part, // likewise, elements and parts of an array or of a slice, they don't overlap

	// only for `Elements` and blocks with `tracks_elements`, never changed in place
	elements:    []Element, // known ones, the index of each is different
	ranges:      []Element_Range, // none of `elements` is there
	lost_ranges: string, // why some of `ranges` were lost, for messages
	length:      Maybe(Term), // of the slice or the dynamic array, nil when it isn't known

	array: int, // for `Elements`, which use also `type` and `value`, see `Value`

	// predicate
	predicate: ^Predicate,
	args:      []Value,

	context_allocator: Term, // the current one when the predicate was created, see `contains_owns`
}

// Elements from `low` to `high` which were taken out of the array into the block with the pointer. Nothing is known about them in
// the original block, `Elements` of a fixed array can still describe its copies.
Part :: struct {
	pointer:   Term,
	type:      string, // of the block, for one element it's the type of the element
	low, high: Term,
}

// An element with a known value. Ownership of its memory is in separate chunks.
Element :: struct {
	index: Term,
	value: Value,
}

// The predicate holds for elements from `low` to `high`, for each of them separately, so their memory doesn't overlap. Their
// values aren't known. When an element is used, it's taken out to `elements`: the predicate is added to the state for its
// value and the range is divided. The array has one owner and it's written only to elements which were taken out, so the
// others stay the same. `low` can be greater than `high` in an empty range.
Element_Range :: struct {
	low, high: Term,
	holds:     Chunk, // the predicate made from the body of `each`, its first argument is the element, it's set later; other
	                  // arguments are everything else which the body uses; `predicate` is nil when the elements are zero
}

// `&base.field` was used. Blocks are split only on fields from here. It's also used for `&base[i]` and `base[i:j]`, where
// `base` is a slice or an array. Their pointers are new symbols. A part never has the same pointer as the whole slice, even
// when it's known to start there, because an empty part can be used and described by contracts after the memory is freed.
// Slices with the same pointer therefore have the same length too.
Field_Address :: struct {
	pointer:     Term,
	type:        string, // of the field, see `memory_type` for parts
	base:        Term,
	struct_type: string, // likewise
	field:       int, // -1 for elements and parts
	text:        string, // for them, how it was written
	offset:      Term, // for them, the index of the element or of the start of the part, `OPAQUE` when it isn't known
	length:      Term, // for them, 1 for an element
}

// The allocator of an owned block whose ownership was given away by `owns` without `from`. Whoever has it can't free the
// block, so when the ownership returns, the allocator is still the same.
Origin :: struct {
	pointer:   Term,
	allocator: Term,
}

// A value which the program had in this type. The solver knows nothing about sizes of integers, so this is how to find out that
// `i + 1` doesn't overflow: `i` must be less than such a value.
Integer :: struct {
	term: Term,
	type: string,
}

// Arithmetic which the program has already done. It would have the same result again.
Operation :: struct {
	operator:    tokenizer.Token_Kind,
	left, right: Term,
	type:        string, // of the result
	result:      Term,
}

// Where a loop is, `name` is how invariants write it.
Position :: struct {
	term: Term,
	name: string,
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
	entity:       int, // for memory of `&T{...}` it's a negative number made from its position
	name:         string,
	type:         string,
	value:        Value, // unless its address is used, then the value is in a block
	pointer:      Term, // of the block, otherwise `OPAQUE`
	has_ended:    bool, // the block doesn't exist anymore
	is_reference: bool, // `x` in `for &x in xs`, it's another name for the memory of `pointer`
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
	old:        ^Scope, // of requirements of the procedure, for `old(...)`
	contexts:   []Value, // current values of `CONTEXT_PARAMS`, never changed in place, `params` have the original ones
	allocators: [dynamic]Term, // parameters which the caller doesn't reset during the call
	missing:    [dynamic]Term, // allocators of arenas which were given away and haven't returned
	static:     Term, // stands for an allocator of immutable static data
	stack:      Term, // likewise, for local variables
	forever:    Term, // likewise, for global variables and everything reachable from them
	globals:    [dynamic]Global, // already used ones
	live:       Term, // likewise, for memory which the caller only keeps live during the call
	places:     []Live_Place, // live parameters of the procedure
	regions:    []Term, // likewise, stand for their allocators, memory from all of them is `live`
	loans:      [dynamic]Loan,
	origins:    [dynamic]Origin,
	addresses:  [dynamic]Field_Address,
	integers:   [dynamic]Integer,
	operations: [dynamic]Operation,
	arrays:     [dynamic]string, // types of arrays from `Value.array`, its absolute value is from 1
	shortened:  [dynamic]Term, // pointers of dynamic arrays from which something was removed, longer copies can exist
	positions:  [dynamic]Position, // for messages
	last_id:    int, // of chunks
	pos:        tokenizer.Pos, // of the current statement
	unfoldings: int, // since the last statement or contract
	nesting:    int, // indentation of the trace
	called:     ^Procedure, // the last one, for the trace
	moved:      Term, // address of memory from `#no_alias` while it's checked what leads there
	results:    []Value, // of `called`
	is_ending:  bool, // the caller is getting memory from `ensures`, nothing can happen to it anymore, so loans don't end
	guard:      Maybe(Term), // a call of `DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD` for this allocator was just executed
	unchecked:  bool, // `#no_bounds_check` applies to the current statement
	jump:       Maybe(Flow), // `or_return` or a similar expression leaves the statement, `exec_block` continues from here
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
	elements: [dynamic]Value, // inside `each`, the index is its `depth`
	owned:   [dynamic]Chunk, // blocks which the assertion has already mentioned, it can't read any other memory
	old:     ^Scope, // of requirements from the same call, for `old(...)`, which can read only `owned` from there
	callee:  ^Procedure, // nil when it's an assertion of the verified procedure
	loan:    int, // the first one of those with `reach` of live arguments of `callee`
	live:    [dynamic]Live_Argument, // for requirements of `callee`
	sources: []Loop_Source, // for invariants
	purpose: string, // for messages, it says what the assertion is for

	context_allocator: Maybe(Term), // of a predicate, contracts have it in `params`

	position: Term, // for invariants, see `Path_Root`

	at_start:   bool, // it's for requirements of the verified procedure when its body starts
	kept:       [dynamic]Kept_Allocator, // arrays which must keep their allocators
	keeps_kept: bool, // the assertion is used again, so allocators are the same as in `kept`, otherwise they are added there

	has_returned: bool, // `described` is needed
	described:    [dynamic]Described_Memory,
	returned:     [dynamic]Live_Argument, // values of `p` in `p via x` with `returned`, for the time after all `ensures`
	given_ranges: [dynamic]Given_Range,
}

// Elements which the assertion gave to the caller, `array` is `id` of their memory.
Given_Range :: struct {
	array:       int,
	using range: Element_Range,
}

// Memory which the assertion gave to the caller. There can be several of them for one assertion.
Described_Memory :: struct {
	assertion: ^Assertion,
	reach:     Reach,
}

// `borrows owns xs` and `invariant owns xs` without `from` say that the dynamic array still has the same allocator as at the
// beginning, or `context.allocator` when it had none.
Kept_Allocator :: struct {
	assertion: ^Assertion,
	allocator: Term, // the one stored in the array
	known:     Maybe(Term), // the array is owned from this allocator
}

// The value is from the time when the assertion was used. For `Scope.live` it was behind an owned pointer and `callee` needs
// live memory in it.
Live_Argument :: struct {
	assertion: ^Assertion,
	value:     Value,
}

// `x` in invariants `p via x`. The loop can't change it.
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
	clone.addresses = slice.clone_to_dynamic(state.addresses[:])
	clone.missing = slice.clone_to_dynamic(state.missing[:])
	clone.integers = slice.clone_to_dynamic(state.integers[:])
	clone.operations = slice.clone_to_dynamic(state.operations[:])
	return clone
}

// Everything follows from contradictory assumptions, so nothing would be verified. This looks for a case which isn't
// contradictory: it adds requirements from `contracts` to the state and unfolds all predicates, until none is left.
// With `with_ensures` it continues with the state after a call of `v.procedure`. The current state doesn't change.
find_state :: proc(v: ^Verifier, state: State, contracts: []Contract = nil, with_ensures := false) -> Possibility {
	// Predicates are unfolded only at the end, so a contradiction outside of them is found before unfolding without end.
	try_path :: proc(v: ^Verifier, contracts: []Contract, with_ensures: bool) -> Possibility {
		scope := Scope{params = v.params, at_start = true}
		for contract in contracts {
			if contract.kind != .Ensures && !produce(v, &scope, contract.assertion) {
				return .Impossible if proves(v, FALSE) else .Possible
			}
		}
		if with_ensures {
			// `ensures` describe all memory which is left to the caller, only facts about values stay.
			clear(&v.chunks)
			clear(&v.shared)
			scope = {params = v.params, old = new_clone(scope), results = make([]Value, len(v.procedure.results))}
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
	original := original_pos(v.p, pos)
	for d in v.p.diagnostics {
		if d.kind == kind && d.pos == original { // other instances can have the same problem
			return
		}
	}
	context.allocator = v.allocator
	report(v.p, kind, pos, format, ..args)
}

// `description` is for the trace, when the goal is long.
proves :: proc(v: ^Verifier, goal: Term, description := "") -> bool {
	if goal == TRUE {
		return true
	}
	if v.step == len(v.steps) {
		append(&v.steps, Step{answer = ask(v, goal, description) == .Proved})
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
		value := Value{term = OPAQUE, fields = make([]Value, len(fields))}
		for field, i in fields {
			value.fields[i] = make_value(v, field.type, is_zero)
		}
		return value
	case .Array:
		value := Value{term = ARRAY}
		if element := element_type(v.p, type); !is_zero && !is_plain(v.p, element) {
			value.fields = make([]Value, 1)
			value.fields[0] = make_value(v, element)
		}
		if tracks_array(v, type) {
			value.array = -new_array(v, type) if is_zero else new_array(v, type)
		}
		return value
	case .String, .Slice:
		value := Value{term = OPAQUE, fields = make([]Value, 2)}
		for &field in value.fields {
			field.term = make_integer(v.solver, 0) if is_zero else make_symbol(v.solver, .Int)
		}
		return value
	case .Dynamic:
		value := Value{term = OPAQUE, fields = make([]Value, DYNAMIC_FIELDS)}
		for &field in value.fields {
			field.term = make_integer(v.solver, 0) if is_zero else make_symbol(v.solver, .Int)
		}
		return value
	case .Unknown:
	}
	return {term = OPAQUE}
}

// Goes through `fields` inside of the value. After an element of an array there can be several results or none, see `Value`.
inner_values :: proc(value: Value, fields: []Place_Field) -> (values: []Value, is_element: bool) {
	values = make([]Value, 1)
	values[0] = value
	for field in fields {
		inner: [dynamic]Value
		for outer in values {
			if field.index >= 0 {
				append(&inner, outer.fields[field.index] if field.index < len(outer.fields) else Value{term = OPAQUE})
			} else if outer.term == ARRAY {
				append(&inner, ..outer.fields)
			} else {
				append(&inner, Value{term = OPAQUE})
			}
		}
		values = inner[:]
		is_element ||= field.index < 0
	}
	return
}

// The pointer in a pointer, a string, a slice or a dynamic array.
data_pointer :: proc(value: Value) -> Term {
	return value.fields[0].term if len(value.fields) > 0 else value.term
}

// The allocator stored in a dynamic array, zero when it's missing.
array_allocator :: proc(v: ^Verifier, array: Value) -> Term {
	return array.fields[3].term if len(array.fields) == DYNAMIC_FIELDS else make_integer(v.solver, 0) // `nil` in assertions
}

// Whether a string, a slice or a dynamic array has no elements, or a pointer is `nil`.
is_empty :: proc(v: ^Verifier, value: Value) -> Term {
	size := value.fields[1].term if len(value.fields) > 0 else value.term
	return make_equal(v.solver, size, make_integer(v.solver, 0))
}

// Nothing is assumed for elements without a size, `make` returns `nil` with the wanted length for them.
assume_nil_is_empty :: proc(v: ^Verifier, value: Value, type: string) {
	memory := memory_type(v.p, type)
	if len(value.fields) > 0 && is_elements(memory) && has_size(v.p, memory) {
		assume(v, make_or(v.solver, make_not(v.solver, is_null(v, data_pointer(value))), is_empty(v, value)))
	}
}

// Whether the value refers to no memory. An empty dynamic array still has some, which its longer copies use too.
proves_no_memory :: proc(v: ^Verifier, value: Value) -> bool {
	return len(value.fields) != DYNAMIC_FIELDS && proves(v, is_empty(v, value)) ||
	       proves(v, is_null(v, data_pointer(value)))
}

// The type of memory to which a pointer, a string, a slice or a dynamic array refers.
memory_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	#partial switch kind {
	case .Pointer:
		return definition[1:]
	case .String, .Slice:
		return strings.concatenate({ELEMENTS, element_type(p, type)})
	case .Dynamic:
		return strings.concatenate({DYNAMIC_ELEMENTS, element_type(p, type)})
	}
	return ""
}

pointed_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	return definition[1:] if kind == .Pointer else ""
}

// A pointer to the block, or a slice or a dynamic array with an unknown length.
pointer_to_block :: proc(v: ^Verifier, block: Chunk) -> (value: Value, type: string) {
	if !is_elements(block.type) {
		return {term = block.pointer}, strings.concatenate({"^", block.type})
	}
	kind := "[dynamic]" if strings.has_prefix(block.type, DYNAMIC_ELEMENTS) else "[]"
	type = strings.concatenate({kind, element_type(v.p, block.type)})
	value = make_value(v, type)
	value.fields[0].term = block.pointer
	value.fields[1].term = block.length.? or_else value.fields[1].term
	return
}

proves_same :: proc(v: ^Verifier, a, b: Value) -> bool {
	if a.term == ARRAY || b.term == ARRAY { // assertions can't read elements, so numbers there don't matter
		is_same := a.term == b.term && a.array == b.array && len(a.fields) == len(b.fields)
		return is_same && raw_data(a.fields) == raw_data(b.fields)
	}
	if len(a.fields) > 0 && len(a.fields) == len(b.fields) {
		for field, i in a.fields {
			proves_same(v, field, b.fields[i]) or_return
		}
		return true
	}
	return a.term != OPAQUE && b.term != OPAQUE && proves(v, make_equal(v.solver, a.term, b.term))
}

// Whether pointers, allocators and values of unknown types are the same, except for the fields in `split`. For arrays it's
// enough when everything known about elements of `a` is true for `b` too.
proves_same_pointers :: proc(v: ^Verifier, a, b: Value, type: string, split: []int = nil) -> bool {
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Boolean, .Number, .Enum:
		return true
	case .Array:
		elements: for element in b.fields {
			for other in a.fields {
				if proves_same_pointers(v, other, element, element_type(v.p, type)) {
					continue elements
				}
			}
			return false
		}
		return a.term == ARRAY && b.term == ARRAY && a.array == b.array
	case .Struct:
		fields := struct_fields(v.p, type)
		if len(a.fields) != len(fields) || len(b.fields) != len(fields) {
			return false
		}
		for field, i in fields {
			if !slice.contains(split, i) {
				proves_same_pointers(v, a.fields[i], b.fields[i], field.type) or_return
			}
		}
		return true
	}
	return proves_same(v, a, b)
}

add_block :: proc(v: ^Verifier, block: Chunk) {
	no_memory := FALSE
	if strings.has_prefix(block.type, DYNAMIC_ELEMENTS) {
		no_memory = is_null(v, block.pointer)
	} else {
		assume(v, make_not(v.solver, is_null(v, block.pointer)))
	}
	for chunk in v.chunks {
		if chunk.kind == .Block && is_same_type(v.p, chunk.type, block.type) {
			is_other := make_not(v.solver, make_equal(v.solver, chunk.pointer, block.pointer))
			assume(v, make_or(v.solver, no_memory, is_other))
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
	if !v.is_ending {
		end_loans(v, chunk, reason) // first, because messages prefer what was lost last
	}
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
		new_value := Value{term = OPAQUE, fields = slice.clone(value.fields)}
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				new_value.fields[i] = forget_numbers(v, value.fields[i], field.type)
			}
		}
		return new_value
	case .Array:
		has_numbers :: proc(p: ^Program, type: string) -> bool {
			#partial switch _, kind := resolve_type(p, type); kind {
			case .Pointer, .String, .Slice, .Dynamic, .Allocator:
				return false
			case .Array:
				return has_numbers(p, element_type(p, type))
			case .Struct:
				for field in struct_fields(p, type) {
					if has_numbers(p, field.type) {
						return true
					}
				}
				return false
			}
			return true
		}
		if value.array == 0 || !has_numbers(v.p, element_type(v.p, type)) {
			break // numbers of other arrays aren't tracked
		}
		new_value := value
		new_value.array = new_array(v, type)
		for chunks in ([]^[dynamic]Chunk{&v.chunks, &v.hidden}) {
			for &chunk in chunks {
				if chunk.kind == .Elements && chunk.array == value.array {
					chunk.array, chunk.value = new_value.array, new_value
					forget_element_numbers(v, &chunk)
				}
			}
		}
		return new_value
	}
	return value
}

// Forgets numbers in elements and everything what depends on them.
forget_element_numbers :: proc(v: ^Verifier, array: ^Chunk) {
	type := element_type(v.p, array.type)
	elements := slice.clone(array.elements)
	for &element in elements {
		element.value = forget_numbers(v, element.value, type)
	}
	ranges: [dynamic]Element_Range
	for range in array.ranges {
		_, kind := resolve_type(v.p, type)
		is_changed := kind == .Struct || kind == .Array
		if range.holds.predicate != nil {
			is_changed = depends_on_numbers(v.p, range.holds.predicate, in_array = true)
		}
		if !is_changed {
			append(&ranges, range)
		} else {
			array.lost_ranges = "numbers in the elements could have been changed through a borrowed pointer"
		}
	}
	array.elements, array.ranges = elements, ranges[:]
}

// Whether the predicate says something about numbers, booleans or enumerations in memory. They can be changed through
// a borrowed pointer, then the predicate doesn't have to hold anymore. With `in_array` the first parameter is in memory too.
depends_on_numbers :: proc(p: ^Program, predicate: ^Predicate, in_array := false) -> bool {
	search :: proc(p: ^Program, visited: ^[dynamic]^Predicate, assertion: ^Assertion, in_array: bool) -> bool {
		for part in assertion.parts {
			if search(p, visited, part, in_array) {
				return true
			}
		}
		for path in assertion.values {
			is_number := is_plain(p, path.types[len(path.steps)]) && !path.is_length
			is_element := in_array && path.root == .Param && path.index == 0
			if is_number && (is_element || slice.contains(full_steps(p, path), "^")) {
				return true
			}
		}
		for bound in ([]^Path{assertion.low, assertion.high}) {
			if bound == nil || bound.is_length { // lengths of slices can't be changed
				continue
			}
			if in_array && bound.root == .Param && bound.index == 0 || slice.contains(full_steps(p, bound^), "^") {
				return true
			}
		}
		if assertion.kind == .Predicate && !slice.contains(visited[:], assertion.predicate) {
			append(visited, assertion.predicate)
			return search(p, visited, assertion.predicate.body, false)
		}
		return false
	}
	visited: [dynamic]^Predicate
	return search(p, &visited, predicate.body, in_array)
}

// Numbers in owned memory could have been changed through a borrowed pointer.
forget_borrowed_numbers :: proc(v: ^Verifier, reach: Reach) {
	for chunks in ([]^[dynamic]Chunk{&v.chunks, &v.hidden}) {
		for i := 0; i < len(chunks); i += 1 {
			chunk := &chunks[i]
			if !slice.contains(reach.chunks, chunk.id) {
				continue
			}
			#partial switch chunk.kind {
			case .Block:
				chunk.value = forget_numbers(v, chunk.value, chunk.type)
				if is_elements(chunk.type) {
					forget_element_numbers(v, chunk)
				}
			case .Elements: // numbers in the array itself are in a block or a variable
				ranges: [dynamic]Element_Range
				for range in chunk.ranges {
					if range.holds.predicate == nil || !depends_on_numbers(v.p, range.holds.predicate) {
						append(&ranges, range)
					} else {
						chunk.lost_ranges = "numbers in memory of elements could have been changed through a borrowed pointer"
					}
				}
				chunk.ranges = ranges[:]
			case .Predicate:
				if depends_on_numbers(v.p, chunk.predicate) {
					reason := "numbers in its memory could have been changed through a borrowed pointer"
					append(&v.lost, Lost_Chunk{chunk^, v.pos, reason})
					trace_chunk(v, "-", chunk^, reason)
					ordered_remove(chunks, i) // the memory stays live, because nobody can free it
					i -= 1
				}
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

// Whether the parameter is from `context` and may be one of the arenas which the procedure requires, because its contract
// doesn't mention it. The procedure can use it, but when it resets an arena, memory from this allocator is lost too. When it
// gives an arena away, it can't use this allocator until the arena returns.
can_be_arena :: proc(procedure: ^Procedure, param: int) -> bool {
	has_arena :: proc(visited: ^[dynamic]^Predicate, assertion: ^Assertion) -> bool {
		for part in assertion.parts {
			if has_arena(visited, part) {
				return true
			}
		}
		if assertion.kind == .Predicate && !slice.contains(visited[:], assertion.predicate) {
			append(visited, assertion.predicate)
			return has_arena(visited, assertion.predicate.body)
		}
		return assertion.kind == .Arena
	}
	mentions :: proc(assertion: ^Assertion, param: int) -> bool {
		for part in assertion.parts {
			if mentions(part, param) {
				return true
			}
		}
		for value in assertion.values {
			if value.root == .Param && value.index == param {
				return true
			}
		}
		return false
	}

	if !is_context(procedure.params[param]) || procedure.proof == nil {
		return false
	}
	is_arena_required := false
	visited: [dynamic]^Predicate
	for contract in procedure.proof.contracts {
		if mentions(contract.assertion, param) {
			return false
		}
		is_arena_required ||= contract.kind != .Ensures && has_arena(&visited, contract.assertion)
	}
	return is_arena_required
}

return_arena :: proc(v: ^Verifier, allocator: Term) {
	for i := 0; i < len(v.missing); {
		if proves(v, make_equal(v.solver, v.missing[i], allocator)) {
			unordered_remove(&v.missing, i)
		} else {
			i += 1
		}
	}
}

// Whether the predicate says about some memory that it's `in` the allocator in its parameter.
shares_from :: proc(predicate: ^Predicate, param: int) -> bool {
	Visited :: struct {
		predicate: ^Predicate,
		param:     int,
	}
	search :: proc(visited: ^[dynamic]Visited, assertion: ^Assertion, param: int) -> bool {
		for part in assertion.parts {
			if search(visited, part, param) {
				return true
			}
		}
		#partial switch assertion.kind {
		case .In:
			return assertion.values[1].index == param
		case .Predicate:
			for value, i in assertion.values {
				inner := Visited{assertion.predicate, i}
				is_param := value.root == .Param && value.index == param && len(value.steps) == 0
				if is_param && !slice.contains(visited[:], inner) {
					append(visited, inner)
					if search(visited, assertion.predicate.body, i) {
						return true
					}
				}
			}
		}
		return false
	}
	visited: [dynamic]Visited
	return search(&visited, predicate.body, param)
}

// The predicate can also describe memory which is `in` allocators from its arguments. They must be there even before it's
// unfolded, because the loan stays when there is nothing to own.
predicate_reach :: proc(chunk: Chunk) -> Reach {
	allocators: [dynamic]Term
	for arg, i in chunk.args {
		if shares_from(chunk.predicate, i) {
			append(&allocators, arg.term)
		}
	}
	return {slice.clone([]int{chunk.id}), allocators[:]}
}

// Whether the predicate, or another one which it uses, contains `owns` without `from`. With `is_dynamic` it looks for
// `owns xs from a` with a dynamic array instead. Such a predicate depends on `context.allocator`, see `uses_allocator`.
contains_owns :: proc(predicate: ^Predicate, is_dynamic := false) -> bool {
	search :: proc(visited: ^[dynamic]^Predicate, assertion: ^Assertion, is_dynamic: bool) -> bool {
		for part in assertion.parts {
			if search(visited, part, is_dynamic) {
				return true
			}
		}
		if assertion.kind == .Predicate && !slice.contains(visited[:], assertion.predicate) {
			append(visited, assertion.predicate)
			return search(visited, assertion.predicate.body, is_dynamic)
		}
		if assertion.kind != .Owns {
			return false
		}
		is_unnamed, path := len(assertion.values) == 1, assertion.values[0]
		if is_dynamic {
			return !is_unnamed && strings.has_prefix(path.types[len(path.steps)], "[dynamic]")
		}
		return is_unnamed
	}
	visited: [dynamic]^Predicate
	return search(&visited, predicate.body, is_dynamic)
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
			case .Block, .Elements:
				if chunk.kind == .Block {
					ok, full_reason = is_live(v, chunk.allocator, reason)
				}
				ranges: [dynamic]Element_Range
				for range in chunk.ranges if ok else nil {
					is_kept, range_reason := true, ""
					predicate := range.holds.predicate
					if predicate != nil && contains_owns(predicate) {
						is_kept = false
						range_reason = fmt.aprintf("%s, some memory of elements may be from the same arena", reason)
					}
					for param, j in predicate.params if predicate != nil else nil {
						if _, kind := resolve_type(v.p, param.type); is_kept && kind == .Allocator {
							is_kept, range_reason = is_live(v, range.holds.args[j].term, reason)
						}
					}
					if is_kept {
						append(&ranges, range)
					} else {
						chunks[i].lost_ranges = range_reason
						end_loans(v, chunk, range_reason)
					}
				}
				chunks[i].ranges = ranges[:]
			case .Shared:
				if find_loan(v, chunk.allocator) < 0 {
					ok, full_reason = is_live(v, chunk.allocator, reason)
				}
			case .Predicate:
				if contains_owns(chunk.predicate) { // the blocks must be checked one by one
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
	for address in v.addresses { // fields are in the same memory as the structure
		if !proves(v, make_equal(v.solver, address.pointer, pointer)) {
			continue
		}
		if proves(v, is_null(v, pointer)) { // the base can be the same, so it could go on forever
			break
		}
		if base := find_shared(v, address.base, allocator); base >= 0 {
			shared := v.shared[base]
			shared.pointer = address.pointer
			append(&v.shared, shared)
			trace_chunk(v, "+", shared)
			return len(v.shared) - 1
		}
	}
	return -1
}

// Pointers in the value are `in allocator`.
add_shared :: proc(v: ^Verifier, value: Value, type: string, allocator: Term, pos: tokenizer.Pos) {
	allocator := allocator
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Pointer, .String, .Slice, .Dynamic:
		pointer := data_pointer(value)
		if pointer == OPAQUE || pointer == make_integer(v.solver, 0) {
			return
		}
		if kind == .String && allocator == v.forever {
			allocator = v.static // strings can't be changed
		}
		added := Chunk{kind = .Shared, pos = pos, pointer = pointer, allocator = allocator}
		wider := -1
		for chunk, i in v.shared {
			if chunk.pointer != pointer {
				continue
			}
			if chunk.allocator == allocator {
				return
			}
			if wider < 0 && is_part_of(v, allocator, chunk.allocator) {
				wider = i
			}
		}
		trace_chunk(v, "+", added)
		if wider >= 0 { // `find_shared` returns the first one, the narrower one is lost less often
			added, v.shared[wider] = v.shared[wider], added
		}
		append(&v.shared, added)
	case .Struct:
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				add_shared(v, value.fields[i], field.type, allocator, pos)
			}
		}
	case .Array:
		for element in value.fields {
			add_shared(v, element, element_type(v.p, type), allocator, pos)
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
	case .Array:
		if index, is_found := array_chunk(v, value); is_found && index >= 0 {
			array := v.chunks[index]
			length := make_integer(v.solver, array_length(array.type))
			if covers_elements(v, array.elements, array.ranges, make_integer(v.solver, 0), length) {
				check_shared_elements(v, array, allocator, pos, purpose) or_return
				index = chunk_index(v, array.id)
				v.chunks[index].ranges, v.chunks[index].lost_ranges = nil, purpose
				end_loans(v, array, purpose)
				return true
			}
		}
		for element in value.fields {
			check_shared(v, element, element_type(v.p, type), allocator, pos, purpose) or_return
		}
		return true
	case .Pointer, .String, .Slice, .Dynamic:
		pointer := data_pointer(value)
		if pointer == OPAQUE {
			break
		}
		if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {
			return true
		}
		wanted := describe_chunk(v, {kind = .Shared, pointer = pointer, allocator = allocator})
		for chunk, i in v.chunks {
			if chunk.kind != .Predicate {
				continue
			}
			arg := movable_arg(v, chunk, allocator)
			if arg >= 0 && proves(v, make_equal(v.solver, data_pointer(chunk.args[arg]), pointer)) {
				lose_chunk(v, i, fmt.aprintf("only `%s` is left", wanted))
				add_shared(v, value, type, allocator, pos)
				return true
			}
		}
		index := find_block(v, pointer, memory_type(v.p, type))
		if index < 0 {
			array_index, _, _ := find_owned_array(v, pointer, memory_type(v.p, type))
			if array_index >= 0 {
				array_index = join_fields(v, array_index)
			}
			if array_index >= 0 {
				base, base_type := pointer_to_block(v, v.chunks[array_index])
				what := "slice" if is_elements(v.chunks[array_index].type) else "array"
				base_purpose := fmt.aprintf("`%s` needs the same for the whole %s", wanted, what)
				return check_shared(v, base, base_type, allocator, pos, base_purpose)
			}
		}
		if index < 0 {
			// Unfolding could have helped.
			if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {
				return true
			}
			// Everything from which it's borrowed can be moved instead.
			if shared := find_shared(v, pointer); shared >= 0 && find_loan(v, v.shared[shared].allocator) >= 0 {
				reach := reach_of(v, v.shared[shared].allocator)
				is_possible := true
				for other in reach.allocators {
					is_possible &&= is_part_of(v, other, allocator)
				}
				for id in reach.chunks {
					is_movable := false
					for chunk in v.chunks {
						if chunk.id != id {
							continue
						}
						is_movable = chunk.kind == .Predicate && movable_arg(v, chunk, allocator) >= 0 ||
						             chunk.kind == .Block && proves(v, make_equal(v.solver, chunk.allocator, allocator))
					}
					is_possible &&= is_movable
				}
				for id in reach.chunks if is_possible else nil {
					for chunk in v.chunks { // it's missing when it was moved with another one
						if chunk.id == id {
							base: Value
							base_type: string
							if chunk.kind == .Predicate {
								arg := movable_arg(v, chunk, allocator)
								base, base_type = chunk.args[arg], chunk.predicate.params[arg].type
							} else {
								base, base_type = pointer_to_block(v, chunk)
							}
							base_purpose := fmt.aprintf("`%s` needs the same for all memory from which it's borrowed", wanted)
							check_shared(v, base, base_type, allocator, pos, base_purpose) or_return
							break
						}
					}
				}
				if is_possible {
					add_shared(v, value, type, allocator, pos)
					return true
				}
			}
			fail(v, pos, "%s, but `%s` isn't proved%s", purpose, wanted, explain_missing(v, .Shared, pointer))
			return
		}
		block := v.chunks[index]
		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {
			fail(v, pos, "%s, but `%s` isn't proved, only `%s` is", purpose, wanted, describe_chunk(v, block))
			return
		}
		if block.is_field { // the whole block must be moved, otherwise the rest of it could never be used as one again
			for chunk, i in v.chunks {
				for part in chunk.parts {
					if is_same_type(v.p, part.type, block.type) && proves(v, make_equal(v.solver, part.pointer, pointer)) {
						array_index := join_fields(v, i)
						if array_index < 0 {
							fail(v, pos, "%s, but `%s` isn't proved%s", purpose, wanted, explain_missing(v, .Block, chunk.pointer))
							return
						}
						base, base_type := pointer_to_block(v, v.chunks[array_index])
						base_purpose := fmt.aprintf("`%s` needs the same for the whole array", wanted)
						return check_shared(v, base, base_type, allocator, pos, base_purpose)
					}
				}
			}
			for address in v.addresses {
				if proves(v, make_equal(v.solver, address.pointer, pointer)) {
					base_purpose := fmt.aprintf("`%s` needs the same for the whole structure", wanted)
					base_type := strings.concatenate({"^", address.struct_type})
					return check_shared(v, {term = address.base}, base_type, allocator, pos, base_purpose)
				}
			}
		}
		are_all_known := false
		if tracks_elements(v, block.type) {
			are_all_known = true
			for shortened in v.shortened { // longer copies can still read elements behind the end
				are_all_known &&= !proves(v, make_equal(v.solver, shortened, pointer))
			}
			zero := make_integer(v.solver, 0)
			are_all_known &&= covers_elements(v, block.elements, block.ranges, zero, value.fields[1].term)
		}
		lose_chunk(v, index, fmt.aprintf("only `%s` is left", wanted))
		add_shared(v, value, type, allocator, pos) // first, because blocks can point to each other
		inner_purpose := fmt.aprintf("`%s` needs the same for all its pointers", wanted)
		if are_all_known {
			return check_shared_elements(v, block, allocator, pos, inner_purpose)
		}
		return check_shared(v, block.value, block.type, allocator, pos, inner_purpose)
	case .Unknown:
	}
	text := type if type != "" else "unknown"
	stop_unsupported(v, pos, "value of type `%s` in memory which is `in %s`", text, describe_term(v, allocator))
	return
}

// Checks the same as `check_shared` for all elements of the array.
check_shared_elements :: proc(
	v: ^Verifier, array: Chunk, allocator: Term, pos: tokenizer.Pos, purpose: string,
) -> (ok: bool) {
	for range in array.ranges {
		if range.holds.predicate == nil || proves(v, make_not(v.solver, make_less(v.solver, range.low, range.high))) ||
		   can_move(v, range.holds, 0, allocator) {
			continue
		}
		fail(v, pos, "%s, but `%s` doesn't say that all pointers in the elements `x` are from `%s`", purpose,
		     describe_chunk(v, range.holds), describe_term(v, allocator))
		return
	}
	for element in array.elements {
		check_shared(v, element.value, element_type(v.p, array.type), allocator, pos, purpose) or_return
	}
	return true
}

// A pointer, a string, a slice or a dynamic array in a parameter which contracts give no memory to, so the memory must only
// be live during the call, including everything reachable from it. The callee can't store pointers there. Contracts can say
// the same about a value behind an owned pointer, which itself can be changed by the callee.
Live_Place :: struct {
	param:     int,
	steps:     []string, // see `full_steps`
	name:      string,
	type:      string,
	assertion: ^Assertion, // `live p^` in `requires` or `borrows`, otherwise nil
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
		case .Each: // all elements of a fixed array are described together, others are described by `owns`
			path := assertion.values[0]
			if _, kind := resolve_type(p, path.types[len(path.steps)]); kind == .Array && assertion.owns_elements {
				append(paths, path)
			}
		case .Owns, .In:
			path := assertion.values[0]
			for path.root == .Element && len(path.steps) == 0 {
				path = path.array^
			}
			append(paths, path)
		case .Predicate:
			append(paths, ..assertion.values)
		}
	}
	collect_live :: proc(p: ^Program, live: ^[dynamic]Live_Place, mentioned: []Path, candidate: Live_Place) {
		for path in mentioned {
			if is_place_in(p, candidate, path) {
				return
			}
		}
		_, kind := resolve_type(p, candidate.type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
		case .Pointer, .String, .Slice, .Dynamic, .Unknown:
			append(live, candidate)
		case .Array:
			if !is_plain(p, candidate.type) {
				append(live, candidate)
			}
		case .Struct:
			for field in struct_fields(p, candidate.type) {
				steps := slice.clone_to_dynamic(candidate.steps)
				append(&steps, field.name)
				name := strings.concatenate({candidate.name, ".", field.name})
				collect_live(p, live, mentioned, {param = candidate.param, steps = steps[:], name = name, type = field.type})
			}
		}
	}

	collect_required :: proc(p: ^Program, live: ^[dynamic]Live_Place, assertion: ^Assertion) {
		for part in assertion.parts {
			collect_required(p, live, part)
		}
		if assertion.kind == .Live {
			path := assertion.values[0]
			index, name := path.index, path_text(path)
			if path.root == .Element {
				index, name = path.array.index, strings.concatenate({path_text(path.array^), "[_]", name[len(path.name):]})
			}
			append(live, Live_Place{index, full_steps(p, path), name, path.types[len(path.steps)], assertion})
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
		if !param.is_constant {
			collect_live(p, &live, mentioned[:], {param = i, name = param.name, type = param.type})
		}
	}
	for contract in procedure.proof.contracts if procedure.proof != nil else nil {
		if contract.kind != .Ensures {
			collect_required(p, &live, contract.assertion)
		}
	}
	return live[:]
}

// Steps with `^` for each read through a pointer, `p.x` and `p^.x` have the same ones. For elements they start with steps of
// the array.
full_steps :: proc(p: ^Program, path: Path) -> []string {
	steps: [dynamic]string
	if path.root == .Element {
		append(&steps, ..full_steps(p, path.array^))
		if _, kind := resolve_type(p, path.array.types[len(path.array.steps)]); kind == .Slice || kind == .Dynamic {
			append(&steps, "^")
		}
		append(&steps, "[_]")
	}
	for step, i in path.steps {
		if step != "^" && pointed_type(p, path.types[i]) != "" {
			append(&steps, "^")
		}
		append(&steps, step)
	}
	return steps[:]
}

// Whether the path refers to the place or to a structure which contains it.
is_place_in :: proc(p: ^Program, place: Live_Place, path: Path) -> bool {
	steps := full_steps(p, path)
	is_inside := path.root == .Param && path.index == place.param && slice.has_prefix(place.steps, steps)
	return is_inside && !slice.contains(place.steps[len(steps):], "^")
}

// Whether `ensures` say that a result can be from the live parameter.
returns_from :: proc(p: ^Program, assertion: ^Assertion, place: Live_Place) -> bool {
	for part in assertion.parts {
		if returns_from(p, part, place) {
			return true
		}
	}
	return assertion.kind == .Live && (len(assertion.values) == 1 || is_place_in(p, place, assertion.values[1]))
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
		loan.reach = join_reach(loan.reach, predicate_reach(chunk))
	}

	_, kind := resolve_type(v.p, type)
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
	case .Array:
		return check_live_array(v, visited, value, type, make_integer(v.solver, 0), OPAQUE, pos, purpose)
	case .Pointer, .String, .Slice, .Dynamic:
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
				is_changed := depends_on_numbers(v.p, chunk.predicate)
				if !is_changed && keeps_live(v.p, chunk.predicate, i) {
					add_owned_reach(v, visited, chunk)
					return true
				}
				if slice.contains(visited.predicates[:], chunk.predicate) { // unfolding it again wouldn't help
					fail(v, pos, "%s, but predicate `%s` %s", purpose, chunk.predicate.name,
					     "depends on numbers or booleans in its memory, which can be changed" if is_changed else
					     "doesn't say it about all pointers in its memory")
					return
				}
				if chunk.predicate.name != "" { // others can be for more elements and they can't use themselves
					append(&visited.predicates, chunk.predicate)
				}
			}
		}
		index := find_block(v, pointer, memory_type(v.p, type), can_split = false)
		if index < 0 {
			if proves_no_memory(v, value) || add_shared_reach(v, visited, pointer) {
				return true
			}
			if array_index, fields, offset := find_owned_array(v, pointer, memory_type(v.p, type)); array_index >= 0 {
				append(&visited.pointers, pointer)
				end := add_offset(v, offset, value.fields[1].term) if len(value.fields) > 0 else OPAQUE
				array_index = join_used_parts(v, array_index, fields, offset, end)
				if array_index < 0 {
					fail(v, pos, "%s, but `%s` isn't proved to be in live memory%s", purpose, describe_term(v, pointer),
					     explain_missing(v, .Block, pointer))
					return
				}
				add_owned_reach(v, visited, v.chunks[array_index])
				outer := v.chunks[array_index].value // the first array on the way to the pointer
				for field in fields {
					if field.index < 0 || field.index >= len(outer.fields) {
						break
					}
					outer = outer.fields[field.index]
				}
				if outer.array != 0 {
					// The pointer refers to the whole array, to its element or to something in it.
					id := v.chunks[array_index].id
					contents_type := fields[len(fields) - 1].type if len(fields) > 0 else v.chunks[array_index].type
					_, contents_kind := resolve_type(v.p, contents_type)
					if contents_kind == .Array { // it gets a new number
						forget_borrowed_numbers(v, {chunks = {id}})
					}
					contents := read_fields(v, v.chunks[chunk_index(v, id)].value, fields, contents_type, pos) or_return
					if contents_kind != .Array {
						forget_borrowed_numbers(v, {chunks = {id}})
					}
					if contents.term == ARRAY && is_elements(memory_type(v.p, type)) {
						return check_live_array(v, visited, contents, contents_type, offset, end, pos, purpose)
					}
					return check_live(v, visited, contents, contents_type, pos, purpose)
				}
				values, _ := inner_values(v.chunks[array_index].value, fields)
				if tracks_elements(v, v.chunks[array_index].type) {
					if len(fields) > 0 && fields[0].at != OPAQUE {
						element, _ := take_element(v, array_index, fields[0].at, pos) or_return
						values, _ = inner_values(element, fields[1:])
						forget_borrowed_numbers(v, {chunks = {v.chunks[array_index].id}})
					} else {
						if check_live_elements(v, visited, array_index, offset, end, pos, purpose) or_return {
							return true
						}
					}
				}
				for contents in values { // other fields of the elements can't be reached through the pointer
					check_live(v, visited, contents, memory_type(v.p, type), pos, purpose) or_return
				}
				return true
			}
			fail(v, pos, "%s, but `%s` isn't proved to be in live memory%s", purpose, describe_term(v, pointer),
			     explain_missing(v, .Block, pointer))
			return
		}
		append(&visited.pointers, pointer)
		add_owned_reach(v, visited, v.chunks[index])
		if tracks_elements(v, v.chunks[index].type) {
			id := v.chunks[index].id
			if check_live_elements(v, visited, index, make_integer(v.solver, 0), value.fields[1].term, pos, purpose) or_return {
				return true
			}
			index = chunk_index(v, id)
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

// Checks elements of a fixed array from `low` to `high`, to the end without `high`.
check_live_array :: proc(
	v: ^Verifier, visited: ^Live_Visited, array: Value, type: string, low, high: Term, pos: tokenizer.Pos, purpose: string,
) -> (ok: bool) {
	if index := array_chunk(v, array) or_return; index >= 0 {
		loan := &v.loans[visited.loan]
		loan.reach = join_reach(loan.reach, {chunks = {v.chunks[index].id}})
		definition, _ := resolve_type(v.p, type)
		end := make_integer(v.solver, array_length(definition)) if high == OPAQUE else high
		if check_live_elements(v, visited, index, low, end, pos, purpose) or_return {
			return true
		}
	}
	for element in array.fields {
		check_live(v, visited, element, element_type(v.p, type), pos, purpose) or_return
	}
	return true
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

// Adds sources of all `p via x` in the invariant. It must be called before the invariants are consumed.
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
	if slice.contains(full_steps(v.p, path), "^") {
		return true // `live_reach` finds it in `v.places`
	}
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
		if is_place_in(v.p, place, path) { // even when it's known to be `nil`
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
		fail(v, v.pos, "invariants own memory reachable from `%s`, so nothing can be `via %s`%s",
		     path_text(source.path), path_text(source.path), explain_missing(v, .Block, data_pointer(source.value)))
		return
	}
	return true
}

is_same_path :: proc(a, b: Path) -> bool {
	return a.root == b.root && a.index == b.index && slice.equal(a.steps, b.steps)
}

Param_Set :: bit_set[0 ..< 64; u64]

// Whether everything reachable from the parameter is live as long as the predicate holds. With `allocators` all of it
// must also be from one of these parameters.
keeps_live :: proc(p: ^Program, predicate: ^Predicate, param: int, allocators: Maybe(Param_Set) = nil) -> bool {
	Visited :: struct {
		predicate:  ^Predicate,
		param:      int,
		allocators: Maybe(Param_Set),
	}
	is_wanted :: proc(assertion: ^Assertion, allocators: Maybe(Param_Set)) -> bool {
		wanted, is_limited := allocators.?
		if !is_limited {
			return true
		}
		return len(assertion.values) > 1 && assertion.values[1].root == .Param && assertion.values[1].index in wanted
	}
	// `param` can also be an element of `each`, then it's `-1 - depth`.
	is_path :: proc(path: Path, param: int, steps: []string) -> bool {
		is_root := path.root == .Param && path.index == param || path.root == .Element && -1 - path.index == param
		return is_root && slice.equal(path.steps, steps)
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
		allocators: Maybe(Param_Set),
	) -> bool {
		search_fields :: proc(
			p: ^Program, visited: ^[dynamic]Visited, known: []^Assertion, param: int, steps: []string, type: string,
			allocators: Maybe(Param_Set),
		) -> bool {
			fields := struct_fields(p, type)
			for field in fields {
				inner := slice.clone_to_dynamic(steps)
				append(&inner, field.name)
				search(p, visited, known, param, inner[:], field.type, allocators) or_return
			}
			return len(fields) > 0
		}
		search_elements :: proc(
			p: ^Program, visited: ^[dynamic]Visited, known: []^Assertion, param: int, steps: []string, type: string,
			allocators: Maybe(Param_Set),
		) -> bool {
			if is_plain(p, element_type(p, type)) {
				return true
			}
			for assertion in known {
				is_about_all := assertion.kind == .Each && assertion.low == nil && assertion.high == nil
				if is_about_all && is_path(assertion.values[0], param, steps) &&
				   search(p, visited, assertion.parts, -1 - assertion.depth, nil, element_type(p, type), allocators) {
					return true
				}
			}
			return false
		}

		definition, kind := resolve_type(p, type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
			return true
		case .Unknown:
			return false
		case .Pointer, .String, .Slice, .Dynamic, .Struct, .Array:
		}
		for assertion, i in known { // other cases can rely on all parts
			if assertion.kind == .And {
				inner := slice.clone_to_dynamic(known[:i])
				append(&inner, ..known[i + 1:])
				append(&inner, ..assertion.parts)
				return search(p, visited, inner[:], param, steps, type, allocators)
			}
		}
		for assertion, i in known {
			switch assertion.kind {
			case .And, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal, .True, .False, .Arena, .Live, .Each:
			case .Equal:
				if says_empty(assertion, param, steps) {
					return true
				}
			case .In:
				if is_path(assertion.values[0], param, steps) && is_wanted(assertion, allocators) {
					return true
				}
			case .Owns:
				if !is_path(assertion.values[0], param, steps) || !is_wanted(assertion, allocators) {
					continue
				}
				if kind != .Pointer {
					return search_elements(p, visited, known, param, steps, type, allocators)
				}
				if _, pointed_kind := resolve_type(p, definition[1:]); pointed_kind == .Struct {
					for other in known { // `n^ in a` is about all fields
						is_shared := other.kind == .In && is_wanted(other, allocators)
						path := other.values[0] if is_shared else {}
						count := len(steps)
						if is_shared && len(path.steps) == count + 1 && path.steps[count] == "^" {
							path.steps = path.steps[:count]
							if is_path(path, param, steps) {
								return true
							}
						}
					}
					return search_fields(p, visited, known, param, steps, definition[1:], allocators)
				}
				inner := slice.clone_to_dynamic(steps)
				append(&inner, "^")
				return search(p, visited, known, param, inner[:], definition[1:], allocators)
			case .Predicate:
				for value, j in assertion.values {
					if !is_path(value, param, steps) {
						continue
					}
					// Structures in memory are finite, so it's enough when each step keeps the memory live.
					next := Visited{assertion.predicate, j, allocators}
					if wanted, is_limited := allocators.?; is_limited {
						inner: Param_Set
						for other, l in assertion.values[:min(len(assertion.values), 64)] {
							if other.root == .Param && len(other.steps) == 0 && other.index in wanted {
								inner += {l}
							}
						}
						next.allocators = inner
					}
					if slice.contains(visited[:], next) {
						return true
					}
					count := len(visited)
					append(visited, next)
					if search(p, visited, {assertion.predicate.body}, j, nil, assertion.predicate.params[j].type, next.allocators) {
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
				if search(p, visited, inner[:], param, steps, type, allocators) {
					return true
				}
			}
		}
		#partial switch kind {
		case .Struct:
			return search_fields(p, visited, known, param, steps, type, allocators)
		case .Array:
			return search_elements(p, visited, known, param, steps, type, allocators)
		}
		return false
	}
	visited: [dynamic]Visited
	append(&visited, Visited{predicate, param, allocators})
	return search(p, &visited, {predicate.body}, param, nil, predicate.params[param].type, allocators)
}

// Whether everything reachable from the argument is from the allocator, so it can be moved there without unfolding the
// predicate. It's known from the definition, so it works for recursive predicates too.
can_move :: proc(v: ^Verifier, holds: Chunk, arg: int, allocator: Term) -> bool {
	allocators: Param_Set
	for param, i in holds.predicate.params[:min(len(holds.args), 64)] {
		_, kind := resolve_type(v.p, param.type)
		if kind == .Allocator && proves(v, make_equal(v.solver, holds.args[i].term, allocator)) {
			allocators += {i}
		}
	}
	return keeps_live(v.p, holds.predicate, arg, allocators)
}

// Returns an index to arguments of the predicate which can be moved to the allocator, or -1. Everything else which the
// predicate owns would be lost, so all other arguments must be numbers or allocators.
movable_arg :: proc(v: ^Verifier, chunk: Chunk, allocator: Term) -> int {
	found := -1
	for param, i in chunk.predicate.params {
		if owns_arena(chunk.predicate.body, i, always = false) {
			return -1
		}
		if _, kind := resolve_type(v.p, param.type); kind == .Allocator || is_plain(v.p, param.type) {
			continue
		}
		if found >= 0 || memory_type(v.p, param.type) == "" {
			return -1
		}
		found = i
	}
	return found if found >= 0 && can_move(v, chunk, found, allocator) else -1
}

eval_path :: proc(v: ^Verifier, scope: ^Scope, path: Path) -> (value: Value, ok: bool) {
	scope := scope.old if path.is_old else scope
	block: Chunk // `value` is from it, set only when some of its fields were taken out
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
	case .Element:
		value = scope.elements[path.index]
	case .Number:
		value.term = make_integer(v.solver, i128(path.index))
	case .Position:
		value.term = scope.position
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
		if index = find_variable(v, local, is_whole = false); index >= 0 && len(path.steps) > 0 {
			block = v.chunks[index]
			value = block.value
			break
		}
		is_owned := false
		for owned in scope.owned {
			if !is_owned && proves(v, make_equal(v.solver, owned.pointer, local.pointer)) {
				value, is_owned = owned.value, true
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
			for owned in scope.owned {
				if owned.type == type && proves(v, make_equal(v.solver, owned.pointer, value.term)) {
					value, found = owned.value, true
					break
				}
			}
			if !found {
				fail(v, path.pos, "`%s` can't be read here, `owns` for its memory must %s", path_text(path),
				     "be in `requires` or `borrows`" if path.is_old else "precede in the same assertion")
				return
			}
		}
		if step == "^" {
			continue
		}
		value = field_value(v, value, type, step)
		if len(block.split) == 0 {
			continue
		}
		field := field_index(v.p, type, step)
		if !slice.contains(block.split, field) {
			block = {}
			continue
		}
		pointer := make_field(v.solver, block.pointer, field)
		is_found := false
		search: for blocks in ([][]Chunk{v.chunks[:], scope.owned[:]}) {
			for candidate in blocks {
				is_same := candidate.kind == .Block && is_same_type(v.p, candidate.type, path.types[i + 1])
				if is_same && proves(v, make_equal(v.solver, candidate.pointer, pointer)) {
					block, is_found = candidate, true
					break search
				}
			}
		}
		value = block.value
		if !is_found {
			fail(v, v.pos, "`%s` can't be read, because its memory isn't owned%s", path_text(path),
			     explain_missing(v, .Block, pointer))
			return
		}
	}
	if len(block.split) > 0 || len(block.parts) > 0 {
		fail(v, v.pos, "`%s` can't be read, because not all of its memory is owned%s", path_text(path),
		     explain_missing(v, .Block, block.pointer))
		return
	}
	return value, true
}

// Returns memory of the slice or of the dynamic array in `each`, it's in `scope.owned`. For a fixed array it returns
// a copy of its `Elements`.
find_elements :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (owned: ^Chunk, ok: bool) {
	path := assertion.values[0]
	array := eval_path(v, scope, path) or_return
	if _, kind := resolve_type(v.p, path.types[len(path.steps)]); kind == .Array {
		index := array_chunk(v, array) or_return
		if index < 0 {
			stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
			return
		}
		return new_clone(v.chunks[index]), true
	}
	for &candidate in scope.owned {
		is_candidate := is_same_type(v.p, candidate.type, memory_type(v.p, path.types[len(path.steps)]))
		if is_candidate && proves(v, make_equal(v.solver, candidate.pointer, data_pointer(array))) {
			return &candidate, true
		}
	}
	fail(v, path.pos, "elements of `%s` can't be read here, `owns` for them must precede in the same assertion",
	     path_text(path))
	return
}

// Returns values which stand for elements of the array in `each`, see `Value`.
eval_elements :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (elements: []Value, ok: bool) {
	path := assertion.values[0]
	array: Value
	if _, kind := resolve_type(v.p, path.types[len(path.steps)]); kind == .Slice || kind == .Dynamic {
		array = (find_elements(v, scope, assertion) or_return).value
	} else {
		array = eval_path(v, scope, path) or_return
	}
	if array.term != ARRAY {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return array.fields, true
}

enter_element :: proc(scope: ^Scope, each: ^Assertion, element: Value) {
	resize(&scope.elements, each.depth + 1)
	scope.elements[each.depth] = element
}

// Whether elements of the memory can be owned in the verified procedure, so their values are tracked.
tracks_elements :: proc(v: ^Verifier, type: string) -> bool {
	if !is_elements(type) {
		return false
	}
	for tracked in v.tracked {
		if is_same_type(v.p, tracked, element_type(v.p, type)) {
			return true
		}
	}
	return false
}

// Like `tracks_elements`, for fixed arrays.
tracks_array :: proc(v: ^Verifier, type: string) -> bool {
	for tracked in v.tracked {
		if is_same_type(v.p, tracked, type) {
			return !is_elements(type)
		}
	}
	return false
}

// Returns a number for `Value.array`. Nothing is known about the array, with the opposite number all elements are zero.
new_array :: proc(v: ^Verifier, type: string) -> int {
	append(&v.arrays, type)
	return len(v.arrays)
}

// Returns an index to `chunks` of what is known about elements of the fixed array, -1 when they aren't tracked. It belongs
// to the value, not to the place where the array is, so copies of the array share it. When an element changes, the array
// gets a new number and `Elements` move to it. Nothing is known about other copies with the old number then.
array_chunk :: proc(v: ^Verifier, array: Value) -> (index: int, ok: bool) {
	contains :: proc(value: Value, array: int) -> bool {
		if value.array == array {
			return true
		}
		for field in value.fields if value.term != ARRAY else nil {
			if contains(field, array) {
				return true
			}
		}
		return false
	}
	if array.array == 0 {
		return -1, true
	}
	for i := 0; i < len(v.chunks); { // predicates can own elements of arrays in their arguments
		is_found := false
		for arg in v.chunks[i].args {
			is_found ||= contains(arg, array.array)
		}
		if is_found && v.unfoldings < MAX_UNFOLDINGS {
			unfold(v, i) or_return
			i = 0
		} else {
			i += 1
		}
	}
	index = -1
	for i := 0; i < len(v.chunks); i += 1 {
		chunk := v.chunks[i]
		if chunk.kind != .Elements || chunk.array != array.array {
			continue
		}
		if index < 0 {
			index = i
			continue
		}
		// A loop hid one of them and the other one is from the loop, or a procedure returns only some elements.
		id := v.chunks[index].id
		ordered_remove(&v.chunks, i)
		for &loan in v.loans {
			if lost, is_there := slice.linear_search(loan.chunks, chunk.id); is_there {
				loan.chunks = slice.concatenate([][]int{loan.chunks[:lost], loan.chunks[lost + 1:]})
				loan.reach = join_reach(loan.reach, {chunks = {id}})
			}
		}
		for element in chunk.elements {
			value, _ := take_element(v, index, element.index, v.pos) or_return
			assume_same(v, value, element.value)
		}
		for range in chunk.ranges {
			add_range(v, index, range) or_return
		}
		return array_chunk(v, array)
	}
	if index < 0 {
		definition, _ := resolve_type(v.p, v.arrays[abs(array.array) - 1])
		chunk := Chunk{kind = .Elements, pos = v.pos, type = definition, value = array, array = array.array}
		if array.array < 0 {
			length := make_integer(v.solver, array_length(definition))
			chunk.ranges = slice.clone([]Element_Range{{low = make_integer(v.solver, 0), high = length}})
		}
		index = len(v.chunks)
		add_chunk(v, chunk)
	}
	return index, true
}

// Both are values of the same element.
assume_same :: proc(v: ^Verifier, a, b: Value) {
	for field, i in a.fields if a.term != ARRAY else nil {
		if i < len(b.fields) {
			assume_same(v, field, b.fields[i])
		}
	}
	if a.term >= 0 && b.term >= 0 {
		assume(v, make_equal(v.solver, a.term, b.term))
	}
	for &chunk in v.chunks {
		if a.array != 0 && chunk.kind == .Elements && chunk.array == b.array {
			chunk.array = a.array
		}
	}
}

// Adds a range to the array. Elements which are already known are left out of it and what holds for them is added
// separately.
add_range :: proc(v: ^Verifier, array: int, range: Element_Range) -> (ok: bool) {
	s := v.solver
	parts: [dynamic]Element_Range
	append(&parts, range)
	for element in v.chunks[array].elements {
		for part, i in parts {
			is_inside := make_and(s, make_not(s, make_less(s, element.index, part.low)), make_less(s, element.index, part.high))
			if !decide(v, is_inside) {
				continue
			}
			before, after := part, part
			before.high, after.low = element.index, make_add(s, element.index, make_integer(s, 1))
			parts[i] = before
			append(&parts, after)
			if range.holds.predicate != nil {
				hold_element(v, v.chunks[array].id, with_element(range.holds, element.value)) or_return
			}
			break
		}
	}
	v.chunks[array].ranges = slice.concatenate([][]Element_Range{v.chunks[array].ranges, parts[:]})
	return true
}

// Returns the array with another value of one element. Nothing is known about the others when `index` is `OPAQUE`.
change_element :: proc(
	v: ^Verifier, array: Value, type: string, index: Term, element: Value, pos: tokenizer.Pos, reason: string,
) -> (changed: Value, ok: bool) {
	changed = add_element(v, array, type, element)
	if array.array == 0 || index == OPAQUE {
		if array.array != 0 && reason != "" {
			chunk := array_chunk(v, changed) or_return
			v.chunks[chunk].lost_ranges = reason
		}
		return changed, true
	}
	chunk := array_chunk(v, array) or_return
	id := v.chunks[chunk].id
	_, i := take_element(v, chunk, index, pos) or_return
	chunk = chunk_index(v, id)
	elements := slice.clone(v.chunks[chunk].elements)
	elements[i].value = element
	v.chunks[chunk].elements, v.chunks[chunk].array, v.chunks[chunk].value = elements, changed.array, changed
	return changed, true
}

chunk_index :: proc(v: ^Verifier, id: int) -> int {
	for chunk, i in v.chunks {
		if chunk.id == id {
			return i
		}
	}
	return -1
}

// Evaluates bounds and everything in the body which isn't about the element, because it can have another value later.
// `is_inside` says that the bounds are valid.
eval_range :: proc(
	v: ^Verifier, scope: ^Scope, assertion: ^Assertion,
) -> (range: Element_Range, is_inside: Term, ok: bool) {
	Params :: struct {
		params: [dynamic]Variable,
		args:   [dynamic]Value,
	}
	// `depth` is of the `each` whose element becomes the first argument. Elements of inner ones stay.
	copy_body :: proc(
		v: ^Verifier, scope: ^Scope, p: ^Params, assertion: ^Assertion, depth: int,
	) -> (copy: ^Assertion, ok: bool) {
		copy_path :: proc(v: ^Verifier, scope: ^Scope, p: ^Params, path: Path, depth: int) -> (copy: Path, ok: bool) {
			copy = path
			#partial switch path.root {
			case .Nil, .Empty_String, .Number:
				return copy, true
			case .Element:
				if path.index == depth {
					copy.root, copy.index, copy.array = .Param, 0, nil
				}
				return copy, true
			}
			copy.is_length = false
			param := Variable{name = path_text(copy), type = path.types[len(path.steps)], entity = -1}
			append(&p.args, eval_path(v, scope, path) or_return)
			append(&p.params, param)
			copy = {pos = path.pos, name = param.name, root = .Param, index = len(p.args) - 1, is_length = path.is_length}
			copy.types = slice.clone([]string{param.type})
			return copy, true
		}

		copy = new_clone(assertion^)
		copy.parts = slice.clone(assertion.parts)
		for &part in copy.parts {
			part = copy_body(v, scope, p, part, depth) or_return
		}
		copy.values = slice.clone(assertion.values)
		for &path in copy.values {
			path = copy_path(v, scope, p, path, depth) or_return
		}
		for bound in ([]^^Path{&copy.low, &copy.high}) {
			if bound^ != nil {
				bound^ = new_clone(copy_path(v, scope, p, bound^^, depth) or_return)
			}
		}
		return copy, true
	}

	s := v.solver
	array := assertion.values[0]
	zero, length := make_integer(s, 0), OPAQUE
	if definition, kind := resolve_type(v.p, array.types[len(array.steps)]); kind == .Array {
		length = make_integer(s, array_length(definition))
	} else {
		length = (eval_path(v, scope, array) or_return).fields[1].term
	}
	assume(v, make_not(s, make_less(s, length, zero)))
	range.low, range.high = zero, length
	for bound, i in ([]^Path{assertion.low, assertion.high}) {
		if bound == nil {
			continue
		}
		term := length_of(v, scope, bound^) or_return if bound.is_length else (eval_path(v, scope, bound^) or_return).term
		if i == 0 {
			range.low = term
		} else {
			range.high = term
		}
	}
	p: Params
	append(&p.params, Variable{name = assertion.element_name, type = element_type(v.p, array.types[len(array.steps)]), entity = -1})
	append(&p.args, Value{term = OPAQUE})
	predicate := new(Predicate)
	predicate.pos, predicate.body = assertion.pos, copy_body(v, scope, &p, assertion.parts[0], assertion.depth) or_return
	predicate.params = p.params[:]
	range.holds = {kind = .Predicate, pos = v.pos, predicate = predicate, args = p.args[:]}
	range.holds.context_allocator = scope_context(v, scope)
	is_inside = make_and(s, make_not(s, make_less(s, range.low, zero)), make_not(s, make_less(s, range.high, range.low)))
	return range, make_and(s, is_inside, make_not(s, make_less(s, length, range.high))), true
}

// Returns what holds for the element.
with_element :: proc(holds: Chunk, element: Value) -> Chunk {
	holds := holds
	holds.args = slice.clone(holds.args)
	holds.args[0] = element
	return holds
}

// Remembers memory which `each` gave to the caller, like `describe_memory`.
describe_elements :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion, holds: Chunk, chunks: []int) {
	if scope.has_returned {
		reach := Reach{slice.clone(chunks), predicate_reach(holds).allocators}
		append(&scope.described, Described_Memory{assertion, reach})
	}
}

// Adds what holds for an element which was taken out of the array with the `id`.
hold_element :: proc(v: ^Verifier, id: int, holds: Chunk) -> (ok: bool) {
	can_split :: proc(p: ^Program, assertion: ^Assertion) -> bool {
		for part in assertion.parts if assertion.kind != .Each else nil {
			if can_split(p, part) {
				return true
			}
		}
		if assertion.kind == .Owns {
			_, kind := resolve_type(p, assertion.values[0].types[len(assertion.values[0].steps)])
			return kind == .Slice || kind == .String
		}
		return assertion.kind == .Or
	}
	add_chunk(v, holds)
	holds := holds
	holds.id = v.last_id
	for &loan in v.loans {
		if slice.contains(loan.chunks, id) {
			loan.reach = join_reach(loan.reach, predicate_reach(holds))
		}
	}
	// Others are unfolded when it's needed.
	if !can_split(v.p, holds.predicate.body) && v.unfoldings < MAX_UNFOLDINGS {
		unfold(v, len(v.chunks) - 1) or_return
	}
	return true
}

// Returns the value of the element and its position in `elements`. `array` is an index to `chunks`, which stays the same. The
// element must be in bounds.
take_element :: proc(
	v: ^Verifier, array: int, index: Term, pos: tokenizer.Pos,
) -> (value: Value, element: int, ok: bool) {
	s := v.solver
	block := v.chunks[array]
	for known, i in block.elements {
		if decide(v, make_equal(s, known.index, index)) {
			return known.value, i, true
		}
	}
	type := element_type(v.p, block.type)
	value = read_fields(v, block.value, {{-1, type, OPAQUE}}, type, pos) or_return
	ranges, taken: [dynamic]Element_Range
	for range in block.ranges {
		is_inside := make_and(s, make_not(s, make_less(s, index, range.low)), make_less(s, index, range.high))
		if !decide(v, is_inside) {
			append(&ranges, range)
			continue
		}
		if range.holds.predicate == nil {
			value = make_value(v, type, is_zero = true)
		} else {
			append(&taken, range)
		}
		before, after := range, range
		before.high, after.low = index, make_add(s, index, make_integer(s, 1))
		for part in ([]Element_Range{before, after}) {
			if !proves(v, make_equal(s, part.low, part.high)) {
				append(&ranges, part)
			}
		}
	}
	element = len(block.elements)
	block.elements = slice.concatenate([][]Element{block.elements, {{index, value}}})
	block.ranges = ranges[:]
	v.chunks[array] = block
	for range in taken {
		hold_element(v, block.id, with_element(range.holds, value)) or_return
	}
	return value, element, true
}

// Unfolds what holds for the element, because the element will change and only other parts of it stay the same.
unfold_element :: proc(v: ^Verifier, element: Value) -> (ok: bool) {
	for chunk, i in v.chunks {
		if chunk.kind == .Predicate && chunk.predicate.name == "" && len(element.fields) > 0 &&
		   raw_data(chunk.args[0].fields) == raw_data(element.fields) && v.unfoldings < MAX_UNFOLDINGS {
			return unfold(v, i)
		}
	}
	return true
}

// Elements from `low` to `high` are replaced by new ones, about which nothing is known, and the following ones move so that
// they start at `new_high`. Without `high` there are no following ones.
replace_elements :: proc(v: ^Verifier, array: int, low, high, new_high: Term) {
	s := v.solver
	elements: [dynamic]Element
	ranges: [dynamic]Element_Range
	shift := make_subtract(s, new_high, high) if high != OPAQUE else OPAQUE
	for element in v.chunks[array].elements {
		if decide(v, make_less(s, element.index, low)) {
			append(&elements, element)
		} else if high != OPAQUE && decide(v, make_not(s, make_less(s, element.index, high))) {
			append(&elements, Element{make_add(s, element.index, shift), element.value})
		}
	}
	for range in v.chunks[array].ranges {
		if decide(v, make_not(s, make_less(s, low, range.high))) {
			append(&ranges, range)
			continue
		}
		if decide(v, make_less(s, range.low, low)) {
			before := range
			before.high = low
			append(&ranges, before)
		}
		if high != OPAQUE && decide(v, make_less(s, high, range.high)) {
			after := range
			if decide(v, make_less(s, after.low, high)) {
				after.low = high
			}
			after.low, after.high = make_add(s, after.low, shift), make_add(s, after.high, shift)
			append(&ranges, after)
		}
	}
	v.chunks[array].elements, v.chunks[array].ranges = elements[:], ranges[:]
}

// Checks that `each` holds and removes what it owns. It goes from `low` to `high` without gaps and everything can be used only
// once, so memory of elements can't overlap.
consume_elements :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (ok: bool) {
	// Whether `want` is the same assertion, or the same one without some allocators. It doesn't compare the first arguments.
	is_weaker :: proc(v: ^Verifier, have, want: Chunk, have_part, want_part: ^Assertion) -> bool {
		is_same :: proc(v: ^Verifier, have, want: Chunk, have_path, want_path: Path) -> bool {
			if have_path.root != want_path.root || have_path.is_length != want_path.is_length ||
			   !slice.equal(have_path.steps, want_path.steps) {
				return false
			}
			if want_path.root == .Param && have_path.index > 0 && want_path.index > 0 {
				return proves_same(v, have.args[have_path.index], want.args[want_path.index])
			}
			return have_path.index == want_path.index
		}
		if have_part.kind != want_part.kind || len(have_part.parts) != len(want_part.parts) ||
		   have_part.predicate != want_part.predicate {
			return false
		}
		is_unnamed := want_part.kind == .Owns && len(want_part.values) == 1
		if len(have_part.values) != len(want_part.values) && !is_unnamed {
			return false
		}
		for path, i in want_part.values {
			is_same(v, have, want, have_part.values[i], path) or_return
		}
		for have_bound, i in ([]^Path{have_part.low, have_part.high}) {
			want_bound := ([]^Path{want_part.low, want_part.high})[i]
			if have_bound == nil || want_bound == nil {
				if have_bound != want_bound {
					return false
				}
				continue
			}
			if !is_same(v, have, want, have_bound^, want_bound^) {
				return false
			}
		}
		for part, i in want_part.parts {
			is_weaker(v, have, want, have_part.parts[i], part) or_return
		}
		return true
	}
	implies :: proc(v: ^Verifier, have, want: Chunk) -> bool {
		if have.predicate == nil || have.predicate.name != "" ||
		   !is_weaker(v, have, want, have.predicate.body, want.predicate.body) {
			return false
		}
		return !contains_owns(want.predicate, is_dynamic = true) ||
		       proves(v, make_equal(v.solver, have.context_allocator, want.context_allocator))
	}
	consume_element :: proc(v: ^Verifier, want: Chunk, purpose: string) -> (ok: bool) {
		for chunk, i in v.chunks {
			if chunk.kind == .Predicate && implies(v, chunk, want) && proves_same(v, chunk.args[0], want.args[0]) {
				lose_chunk(v, i, purpose)
				return true
			}
		}
		scope := Scope{params = want.args, context_allocator = want.context_allocator, purpose = purpose}
		return consume(v, &scope, want.predicate.body)
	}

	s := v.solver
	owned := find_elements(v, scope, assertion) or_return
	wanted, is_inside := eval_range(v, scope, assertion) or_return
	name, type := path_text(assertion.values[0]), element_type(v.p, owned.type)
	if !proves(v, is_inside) {
		low := path_text(assertion.low^) if assertion.low != nil else ""
		high := path_text(assertion.high^) if assertion.high != nil else ""
		fail(v, v.pos, "%s, but it isn't proved that `%s[%s:%s]` is in bounds", scope.purpose, name, low, high)
		return
	}

	first_lost, first_given := len(v.lost), len(scope.given_ranges)
	ranges := slice.clone_to_dynamic(owned.ranges)
	kept: [dynamic]Element_Range // parts of `ranges` which were already used or aren't needed
	at := wanted.low
	walk: for !proves(v, make_equal(s, at, wanted.high)) {
		for element in owned.elements {
			if !proves(v, make_equal(s, element.index, at)) {
				continue
			}
			if !decide(v, make_less(s, at, wanted.high)) {
				break walk
			}
			purpose := fmt.aprintf("%s, for element `%s[%s]`", scope.purpose, name, describe_number(v, at))
			consume_element(v, with_element(wanted.holds, element.value), purpose) or_return
			at = make_add(s, at, make_integer(s, 1))
			continue walk
		}

		selected, is_same := -1, false
		for range, i in ranges { // it can be empty and end here
			if is_same || !proves(v, make_and(s, make_not(s, make_less(s, at, range.low)), make_not(s, make_less(s, range.high, at)))) {
				continue
			}
			selected, is_same = i, implies(v, range.holds, wanted.holds)
		}
		if selected >= 0 {
			range := ranges[selected]
			ordered_remove(&ranges, selected)
			end := range.high
			if !proves(v, make_not(s, make_less(s, wanted.high, end))) {
				if proves(v, make_not(s, make_less(s, end, wanted.high))) || decide(v, make_less(s, wanted.high, end)) {
					end = wanted.high
				}
			}
			before, after := range, range
			before.high, after.low = at, end
			if range.holds.predicate == nil { // nothing is owned
				append(&kept, range)
			} else {
				append(&kept, before, after)
				append(&scope.given_ranges, Given_Range{owned.id, {at, end, range.holds}})
			}
			if !is_same && decide(v, make_less(s, at, end)) {
				// It's enough to check it for any element, because nothing else is known about this one. No other memory may be
				// used for it, because there are more elements and each of them would need its own.
				element := read_fields(v, owned.value, {{-1, type, OPAQUE}}, type, v.pos) or_return
				if range.holds.predicate == nil {
					element = make_value(v, type, is_zero = true)
				}
				chunks := v.chunks
				v.chunks = make([dynamic]Chunk)
				if range.holds.predicate != nil {
					add_chunk(v, with_element(range.holds, element))
				}
				purpose := fmt.aprintf("%s, for elements from `%s[%s]`", scope.purpose, name, describe_number(v, at))
				consume_element(v, with_element(wanted.holds, element), purpose) or_return
				v.chunks = chunks
			}
			at = end
			continue
		}
		if !decide(v, make_less(s, at, wanted.high)) {
			break
		}
		for element in owned.elements {
			if decide(v, make_equal(s, element.index, at)) {
				continue walk
			}
		}
		for range in ranges {
			if decide(v, make_and(s, make_not(s, make_less(s, at, range.low)), make_less(s, at, range.high))) {
				continue walk
			}
		}
		reason := fmt.aprintf("\n\townership of elements was lost: %s", owned.lost_ranges) if owned.lost_ranges != "" else ""
		what := describe_chunk(v, owned^)
		fail(v, v.pos, "%s, but nothing is known about `%s[%s]`%s\n\towned here: %s", scope.purpose, name, describe_number(v, at),
		     reason, fmt.aprintf("`%s`", what) if what != "" else "nothing")
		return
	}
	append(&kept, ..ranges[:])
	if owned.kind == .Elements { // what was used is lost now, for blocks it happened when the block was lost
		for i := 0; i < len(kept); {
			if proves(v, make_equal(s, kept[i].low, kept[i].high)) {
				ordered_remove(&kept, i)
			} else {
				i += 1
			}
		}
		v.chunks[chunk_index(v, owned.id)].ranges = kept[:]
		if len(scope.given_ranges) > first_given {
			if !v.is_ending {
				end_loans(v, owned^, scope.purpose)
			}
			given: [dynamic]Element_Range
			v.last_id += 1
			for &range in scope.given_ranges[first_given:] {
				range.array = v.last_id
				append(&given, range.range)
			}
			lost := owned^
			lost.id, lost.elements, lost.ranges = v.last_id, nil, given[:]
			append(&v.lost, Lost_Chunk{lost, v.pos, scope.purpose})
			trace_chunk(v, "-", lost, scope.purpose)
		}
	}
	owned.ranges = kept[:]
	chunks: [dynamic]int
	for lost in v.lost[first_lost:] {
		if lost.kind != .Shared {
			append(&chunks, lost.id)
		}
	}
	describe_elements(v, scope, assertion, wanted.holds, chunks[:])
	return true
}

// Checks elements from `low` to `high`, the callee can reach only them. Returns false when not all of them are known, then
// only facts about any element of the array can help.
check_live_elements :: proc(
	v: ^Verifier, visited: ^Live_Visited, array: int, low, high: Term, pos: tokenizer.Pos, purpose: string,
) -> (is_known: bool, ok: bool) {
	s := v.solver
	type := element_type(v.p, v.chunks[array].type)
	is_bounded := low != OPAQUE && high != OPAQUE
	for range in v.chunks[array].ranges {
		if range.holds.predicate == nil || is_bounded && proves(v, make_not(s, make_less(s, low, range.high))) ||
		   is_bounded && proves(v, make_not(s, make_less(s, range.low, high))) {
			continue
		}
		is_changed := depends_on_numbers(v.p, range.holds.predicate, in_array = v.chunks[array].kind == .Block)
		if is_changed || !keeps_live(v.p, range.holds.predicate, 0) {
			fail(v, pos, "%s, but `%s` %s", purpose, describe_chunk(v, range.holds),
			     "depends on numbers or booleans in the elements, which can be changed" if is_changed else
			     "doesn't say it about all pointers in the elements `x`")
			return
		}
		loan := &v.loans[visited.loan]
		loan.reach = join_reach(loan.reach, {allocators = predicate_reach(range.holds).allocators})
	}
	forget_borrowed_numbers(v, {chunks = {v.chunks[array].id}})
	elements, ranges := v.chunks[array].elements, v.chunks[array].ranges
	for element in elements {
		is_before := is_bounded && proves(v, make_less(s, element.index, low))
		if !is_before && !(is_bounded && proves(v, make_not(s, make_less(s, element.index, high)))) {
			check_live(v, visited, element.value, type, pos, purpose) or_return
		}
	}
	if !is_bounded {
		return false, true
	}
	return covers_elements(v, elements, ranges, low, high), true
}

// Whether something is known about all elements from `low` to `high`.
covers_elements :: proc(v: ^Verifier, elements: []Element, ranges: []Element_Range, low, high: Term) -> bool {
	s := v.solver
	unused := slice.clone_to_dynamic(ranges)
	at := low
	walk: for !proves(v, make_not(s, make_less(s, at, high))) {
		for element in elements {
			if proves(v, make_equal(s, element.index, at)) {
				at = make_add(s, at, make_integer(s, 1))
				continue walk
			}
		}
		for range, i in unused {
			if proves(v, make_and(s, make_not(s, make_less(s, at, range.low)), make_not(s, make_less(s, range.high, at)))) {
				at = range.high
				unordered_remove(&unused, i)
				continue walk
			}
		}
		return false
	}
	return true
}

field_value :: proc(v: ^Verifier, value: Value, struct_type, name: string) -> Value {
	for field, i in struct_fields(v.p, struct_type) {
		if field.name == name && i < len(value.fields) {
			return value.fields[i]
		}
	}
	return {term = OPAQUE}
}

// `path` is the one in `len(...)`.
length_of :: proc(v: ^Verifier, scope: ^Scope, path: Path) -> (length: Term, ok: bool) {
	if definition, kind := resolve_type(v.p, path.types[len(path.steps)]); kind == .Array {
		return make_integer(v.solver, array_length(definition)), true
	}
	value := eval_path(v, scope, path) or_return
	return value.fields[1].term if len(value.fields) > 1 else OPAQUE, true
}

eval_comparison :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (condition: Term, ok: bool) {
	values := assertion.values
	if len(values) == 2 && (values[0].is_length || is_integer(v.p, values[0].types[len(values[0].steps)])) {
		s := v.solver
		numbers: [2]Term
		for path, i in values {
			type := path.types[len(path.steps)]
			if path.is_length {
				numbers[i] = length_of(v, scope, path) or_return
				type = "int"
			} else {
				numbers[i] = (eval_path(v, scope, path) or_return).term
			}
			if numbers[i] == OPAQUE {
				numbers[i] = make_symbol(s, .Int)
			}
			if low, _, is_known := integer_range(v.p, type, word_bits = 64); is_known && (low == 0 || path.is_length) {
				assume(v, make_not(s, make_less(s, numbers[i], make_integer(s, 0))))
			}
			append(&v.integers, Integer{numbers[i], type})
		}
		a, b := numbers[0], numbers[1]
		#partial switch assertion.kind {
		case .Equal:
			return make_equal(s, a, b), true
		case .Not_Equal:
			return make_not(s, make_equal(s, a, b)), true
		case .Less:
			return make_less(s, a, b), true
		case .Less_Equal:
			return make_not(s, make_less(s, b, a)), true
		case .Greater:
			return make_less(s, b, a), true
		case .Greater_Equal:
			return make_not(s, make_less(s, a, b)), true
		}
		unreachable()
	}
	a := eval_path(v, scope, assertion.values[0]) or_return
	if assertion.kind == .True || assertion.kind == .False {
		return make_not(v.solver, a.term) if assertion.kind == .False else a.term, true
	}
	b := eval_path(v, scope, assertion.values[1]) or_return
	for value, i in ([]Value{a, b}) {
		path := assertion.values[i]
		assume_nil_is_empty(v, value, path.types[len(path.steps)])
	}
	if assertion.values[0].root == .Empty_String {
		condition = is_empty(v, b)
	} else if assertion.values[1].root == .Empty_String {
		condition = is_empty(v, a)
	} else {
		condition = make_equal(v.solver, data_pointer(a), data_pointer(b)) // empty slices don't have to be `nil`
	}
	return make_not(v.solver, condition) if assertion.kind == .Not_Equal else condition, true
}

// Where the memory can be, if `live p` or `p via x` holds.
live_reach :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (reach: Reach) {
	has_source := len(assertion.values) > 1
	places := live_places(v.p, scope.callee) if scope.callee != nil else v.places
	if scope.callee == nil && !has_source && !scope.at_start {
		return reach_of(v, v.live)
	}
	for place, i in places {
		is_source := !has_source || is_place_in(v.p, place, assertion.values[1])
		if place.assertion == assertion if scope.at_start else is_source {
			reach = join_reach(reach, v.loans[scope.loan + i].reach if scope.callee != nil else reach_of(v, v.regions[i]))
		}
	}
	return
}

// Returns an allocator of memory from `live_reach`. It can add a loan.
live_region :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> Term {
	for source in scope.sources {
		if len(assertion.values) > 1 && is_same_path(source.path, assertion.values[1]) {
			return source.region
		}
	}
	return region_of(v, live_reach(v, scope, assertion))
}

// Checks that all pointers in the value refer to memory from the region. It can add loans.
check_region :: proc(
	v: ^Verifier, value: Value, type: string, region: Term, assertion: ^Assertion, purpose: string,
) -> (ok: bool) {
	#partial switch _, kind := resolve_type(v.p, type); kind {
	case .Struct:
		fields := struct_fields(v.p, type)
		if len(fields) == len(value.fields) {
			for field, i in fields {
				check_region(v, value.fields[i], field.type, region, assertion, purpose) or_return
			}
			return true
		}
	case .Array:
		for element in value.fields {
			check_region(v, element, element_type(v.p, type), region, assertion, purpose) or_return
		}
		return true
	case .Pointer, .String, .Slice, .Dynamic:
		pointer := data_pointer(value)
		if pointer != OPAQUE && (proves_no_memory(v, value) || find_shared(v, pointer, region) >= 0) {
			return true
		}
	}
	if len(reach_of(v, region).chunks) == 0 {
		return check_shared(v, value, type, region, v.pos, purpose)
	}
	// It may point to owned memory from which the loop borrows.
	reach := value_reach(v, value, type, v.pos, purpose) or_return
	if !is_part_of(v, region_of(v, reach), region) {
		fail(v, v.pos, "%s, but `%s` isn't proved%s", purpose, assertion_text(assertion),
		     explain_missing(v, .Block, data_pointer(value)))
		return
	}
	return true
}

// Evaluates `owns` or `in`. The chunk has no `value`, it's returned separately.
eval_memory :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (chunk: Chunk, value: Value, ok: bool) {
	path := assertion.values[0]
	value = eval_path(v, scope, path) or_return
	allocator: Term
	type := path.types[len(path.steps)]
	if len(assertion.values) == 1 {
		_, kind := resolve_type(v.p, type)
		allocator = array_allocator(v, value) if kind == .Dynamic else make_symbol(v.solver, .Int)
	} else {
		allocator = (eval_path(v, scope, assertion.values[1]) or_return).term
	}
	chunk = {
		kind      = .Block if assertion.kind == .Owns else .Shared,
		pos       = v.pos,
		pointer   = data_pointer(value),
		allocator = allocator,
		type      = memory_type(v.p, type),
	}
	chunk.is_unnamed = assertion.kind == .Owns && len(assertion.values) == 1
	if chunk.pointer == OPAQUE || chunk.allocator == OPAQUE {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return chunk, value, true
}

// For `p in a`, where `p` can also be a structure or a fixed array.
eval_shared :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (value: Value, allocator: Term, ok: bool) {
	value = eval_path(v, scope, assertion.values[0]) or_return
	allocator = (eval_path(v, scope, assertion.values[1]) or_return).term
	if value.term == OPAQUE && len(value.fields) == 0 || allocator == OPAQUE {
		stop_unsupported(v, assertion.pos, "`%s`", assertion_text(assertion))
		return
	}
	return value, allocator, true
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
	chunk = {kind = .Predicate, pos = v.pos, predicate = assertion.predicate, context_allocator = scope_context(v, scope)}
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

// `context.allocator` for which the assertion holds. In invariants it's the current one.
scope_context :: proc(v: ^Verifier, scope: ^Scope) -> Term {
	if allocator, is_known := scope.context_allocator.?; is_known {
		return allocator
	}
	procedure := scope.callee if scope.callee != nil else v.procedure
	for param, i in procedure.params {
		if param.name == "context.allocator" {
			return scope.params[i].term
		}
	}
	return make_symbol(v.solver, .Int)
}

// Whether the dynamic array has no allocator yet.
misses_allocator :: proc(v: ^Verifier, array: Value) -> Term {
	zero := make_integer(v.solver, 0)
	for param, i in v.procedure.params { // these are never empty, see `docs/en/usage.md`
		if _, kind := resolve_type(v.p, param.type); kind == .Allocator && i < len(v.params) {
			fact := make_not(v.solver, make_equal(v.solver, v.params[i].term, zero))
			if !slice.contains(v.facts[:], fact) {
				assume(v, fact)
			}
		}
	}
	return make_equal(v.solver, array_allocator(v, array), zero)
}

// Whether the dynamic array uses `allocator`. One without any uses `context.allocator`, so then these must be the same.
uses_allocator :: proc(v: ^Verifier, array: Value, allocator, context_allocator: Term) -> Term {
	s := v.solver
	is_missing := misses_allocator(v, array)
	is_same := make_equal(s, array_allocator(v, array), allocator)
	is_context := make_equal(s, allocator, context_allocator)
	return make_or(s, make_and(s, make_not(s, is_missing), is_same), make_and(s, is_missing, is_context))
}

// Whether the dynamic array still uses the allocator from the time when the assertion was used first. Fails when it wasn't
// used, for example because the other side of `or` held.
keeps_allocator :: proc(
	v: ^Verifier, scope: ^Scope, assertion: ^Assertion, array: Value,
) -> (condition: Term, kept: Kept_Allocator, ok: bool) {
	if !scope.keeps_kept {
		return
	}
	s := v.solver
	for other in scope.kept {
		if other.assertion == assertion {
			allocator := array_allocator(v, array)
			was_missing := make_equal(s, other.allocator, make_integer(s, 0))
			has_new := make_and(s, was_missing, make_equal(s, allocator, scope_context(v, scope)))
			return make_or(s, make_equal(s, allocator, other.allocator), has_new), other, true
		}
	}
	return
}

// Remembers memory which the assertion describes, `chunks` are owned by it. Inside `each` it's called without elements too,
// because the caller can know that the array has none when the procedure doesn't.
describe_memory :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion, chunks: []int = nil) -> (ok: bool) {
	if !scope.has_returned {
		return true
	}
	reach := Reach{chunks = slice.clone(chunks)}
	#partial switch assertion.kind {
	case .And:
		for part in assertion.parts {
			describe_memory(v, scope, part) or_return
		}
		return true
	case .Predicate:
		chunk := eval_predicate(v, scope, assertion) or_return
		reach.allocators = predicate_reach(chunk).allocators
	case .In:
		reach.allocators = slice.clone([]Term{(eval_path(v, scope, assertion.values[1]) or_return).term})
	case .Live:
		if assertion.returned == nil { // otherwise there are more assertions about the same memory
			reach = live_reach(v, scope, assertion)
		}
	}
	append(&scope.described, Described_Memory{assertion, reach})
	return true
}

// Where `p` can be when `p via x` has `returned`. It must be called after all `ensures`.
returned_reach :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (reach: Reach, ok: bool) {
	for memory in scope.described {
		if slice.contains(assertion.returned.assertions, memory.assertion) {
			reach = join_reach(reach, memory.reach)
		}
	}
	for path in assertion.returned.allocators {
		reach = join_reach(reach, {allocators = {(eval_path(v, scope, path) or_return).term}})
	}
	for i in assertion.returned.places {
		reach = join_reach(reach, v.loans[scope.loan + i].reach if scope.callee != nil else reach_of(v, v.regions[i]))
	}
	return reach, true
}

// `owns` without `from` doesn't say which allocator the block is from, but it can be known from earlier.
restore_allocator :: proc(v: ^Verifier, block: ^Chunk) {
	if block.is_unnamed {
		for local in v.locals {
			is_in_memory := local.pointer != OPAQUE && !local.is_reference && !local.has_ended
			if is_in_memory && proves(v, make_equal(v.solver, local.pointer, block.pointer)) {
				block.allocator, block.is_unnamed = v.stack, false
				break
			}
		}
	}
	if block.is_unnamed {
		taken: for chunk in v.chunks {
			for part in chunk.parts {
				if is_same_type(v.p, part.type, block.type) && proves(v, make_equal(v.solver, part.pointer, block.pointer)) {
					block.allocator, block.is_unnamed, block.is_field = chunk.allocator, chunk.is_unnamed, true
					break taken
				}
			}
		}
	}
	if block.is_unnamed && !block.is_field {
		search: for address in v.addresses {
			is_type := is_same_type(v.p, address.type, block.type)
			if !is_type || !proves(v, make_equal(v.solver, address.pointer, block.pointer)) {
				continue
			}
			for chunk in v.chunks {
				if slice.contains(chunk.split, address.field) && proves(v, make_equal(v.solver, chunk.pointer, address.base)) {
					block.allocator, block.is_unnamed, block.is_field = chunk.allocator, chunk.is_unnamed, true
					break search
				}
			}
		}
	}
	if block.is_unnamed && !block.is_field {
		for origin, i in v.origins {
			if proves(v, make_equal(v.solver, origin.pointer, block.pointer)) {
				block.allocator, block.is_unnamed = origin.allocator, false
				unordered_remove(&v.origins, i)
				break
			}
		}
	}
}

// `owns xs` holds for a slice or a string which is `nil` too. The path is split when it isn't known.
owns_nothing :: proc(v: ^Verifier, scope: ^Scope, memory: Chunk, value: Value, assertion: ^Assertion) -> bool {
	if !is_elements(memory.type) {
		return false
	}
	path := assertion.values[0]
	assume_nil_is_empty(v, value, path.types[len(path.steps)])
	if !decide(v, is_null(v, memory.pointer), fmt.tprintf("%s == nil", path_text(path))) {
		return false
	}
	nothing := memory
	nothing.value = make_value(v, memory.type, is_zero = true)
	append(&scope.owned, nothing) // `each` can mention its elements
	return true
}

// Adds what the assertion says to the state.
produce :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (ok: bool) {
	switch assertion.kind {
	case .And:
		for part in assertion.parts {
			produce(v, scope, part) or_return
		}
	case .Each:
		if assertion.owns_elements {
			array := find_elements(v, scope, assertion) or_return
			range, is_inside := eval_range(v, scope, assertion) or_return
			assume(v, is_inside)
			if array.kind == .Elements {
				index := chunk_index(v, array.id)
				add_range(v, index, range) or_return
				trace_chunk(v, "elements", v.chunks[index])
				describe_elements(v, scope, assertion, range.holds, {array.id})
				return true
			}
			for &chunk in v.chunks { // there is no memory when the array is `nil`
				if chunk.id == array.id {
					chunk.ranges = slice.concatenate([][]Element_Range{chunk.ranges, {range}})
					trace_chunk(v, "elements", chunk)
				}
			}
			describe_elements(v, scope, assertion, range.holds, {array.id})
			return true
		}
		describe_memory(v, scope, assertion.parts[0]) or_return
		for element in eval_elements(v, scope, assertion) or_return {
			enter_element(scope, assertion, element)
			produce(v, scope, assertion.parts[0]) or_return
		}
	case .Or:
		last := len(assertion.parts) - 1
		for part in assertion.parts[:last] {
			if decide(v, eval_comparison(v, scope, part) or_return) {
				return true
			}
		}
		return produce(v, scope, assertion.parts[last])
	case .Equal, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal, .True, .False:
		assume(v, eval_comparison(v, scope, assertion) or_return)
	case .Owns:
		block, value := eval_memory(v, scope, assertion) or_return
		if strings.has_prefix(block.type, DYNAMIC_ELEMENTS) {
			path := assertion.values[0]
			assume_nil_is_empty(v, value, path.types[len(path.steps)])
			if condition, kept, is_kept := keeps_allocator(v, scope, assertion, value); is_kept {
				assume(v, condition)
				if allocator, is_known := kept.known.?; is_known {
					block.allocator, block.is_unnamed = allocator, false
				}
			} else if block.is_unnamed && !scope.keeps_kept {
				append(&scope.kept, Kept_Allocator{assertion = assertion, allocator = array_allocator(v, value)})
			}
			assume(v, make_or(v.solver, make_not(v.solver, misses_allocator(v, value)), is_null(v, block.pointer)))
			if !block.is_unnamed {
				assume(v, uses_allocator(v, value, block.allocator, scope_context(v, scope)))
			}
			if proves(v, is_null(v, block.pointer)) {
				block.value = make_value(v, block.type, is_zero = true)
				append(&scope.owned, block) // `each` can mention its elements
				return true
			}
		} else if owns_nothing(v, scope, block, value, assertion) {
			return true
		} else if !block.is_unnamed { // otherwise it can be an empty part of something
			assume(v, make_not(v.solver, is_empty(v, value)))
		}
		block.value = make_value(v, block.type)
		if is_elements(block.type) {
			block.length = value.fields[1].term
		}
		restore_allocator(v, &block)
		add_block(v, block)
		block.id = v.last_id
		append(&scope.owned, block)
		describe_memory(v, scope, assertion, {v.last_id}) or_return
	case .Predicate:
		chunk := eval_predicate(v, scope, assertion) or_return
		for arg, i in chunk.args {
			if len(v.missing) > 0 && owns_arena(chunk.predicate.body, i, always = true) {
				return_arena(v, arg.term)
			}
		}
		add_chunk(v, chunk)
		describe_memory(v, scope, assertion, {v.last_id}) or_return
	case .In:
		path := assertion.values[0]
		type := path.types[len(path.steps)]
		if _, kind := resolve_type(v.p, type); kind == .Struct || kind == .Array {
			value, allocator := eval_shared(v, scope, assertion) or_return
			add_shared(v, value, type, allocator, v.pos)
			describe_memory(v, scope, assertion) or_return
			return true
		}
		shared, _ := eval_memory(v, scope, assertion) or_return
		if shared.pointer != make_integer(v.solver, 0) {
			append(&v.shared, shared)
			trace_chunk(v, "+", shared)
		}
		describe_memory(v, scope, assertion) or_return
	case .Live:
		path := assertion.values[0]
		value := eval_path(v, scope, path) or_return
		describe_memory(v, scope, assertion) or_return
		if assertion.returned != nil {
			eval_path(v, scope, assertion.values[1]) or_return // reports when it can't be read
			append(&scope.returned, Live_Argument{assertion, value})
			return true
		}
		add_shared(v, value, path.types[len(path.steps)], live_region(v, scope, assertion), v.pos)
	case .Arena:
		arena := eval_arena(v, scope, assertion) or_return
		for other in usable_allocators(v) {
			assume(v, make_not(v.solver, make_equal(v.solver, other, arena.allocator)))
		}
		return_arena(v, arena.allocator)
		add_chunk(v, arena)
	}
	return true
}

// Checks that the assertion holds and removes memory which it owns. If the path continues, `invalidate` must follow.
consume :: proc(v: ^Verifier, scope: ^Scope, assertion: ^Assertion) -> (ok: bool) {
	first_lost := len(v.lost)
	defer if ok && scope.has_returned && (assertion.kind == .Owns || assertion.kind == .Predicate || assertion.kind == .In) {
		chunks: [dynamic]int
		for lost in v.lost[first_lost:] {
			if lost.kind != .Shared {
				append(&chunks, lost.id)
			}
		}
		ok = describe_memory(v, scope, assertion, chunks[:])
	}
	switch assertion.kind {
	case .And:
		for part in assertion.parts {
			consume(v, scope, part) or_return
		}
	case .Each:
		if assertion.owns_elements {
			return consume_elements(v, scope, assertion)
		}
		describe_memory(v, scope, assertion.parts[0]) or_return
		for element in eval_elements(v, scope, assertion) or_return {
			enter_element(scope, assertion, element)
			consume(v, scope, assertion.parts[0]) or_return
		}
	case .Or:
		last := len(assertion.parts) - 1
		for part in assertion.parts[:last] {
			if decide(v, eval_comparison(v, scope, part) or_return) {
				return true
			}
		}
		return consume(v, scope, assertion.parts[last])
	case .Equal, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal, .True, .False:
		if !proves(v, eval_comparison(v, scope, assertion) or_return) {
			fail(v, v.pos, "%s, but `%s` isn't proved", scope.purpose, assertion_text(assertion))
			return
		}
	case .Owns:
		wanted, value := eval_memory(v, scope, assertion) or_return
		if strings.has_prefix(wanted.type, DYNAMIC_ELEMENTS) {
			if !wanted.is_unnamed && !proves(v, uses_allocator(v, value, wanted.allocator, scope_context(v, scope))) {
				reason := ""
				if name := describe_term(v, array_allocator(v, value)); proves(v, misses_allocator(v, value)) {
					reason = "\n\tit has no allocator yet, so it would use `context.allocator`, `make` can set another one"
				} else if name != "?" {
					reason = fmt.aprintf("\n\tit uses `%s`", name)
				}
				for chunk in v.chunks {
					if reason == "" && chunk.kind == .Block && chunk.pointer == wanted.pointer {
						reason = fmt.aprintf("\n\towned here: `%s` (from %s)", describe_chunk(v, chunk),
						                     position_text(v.p, chunk.pos))
					}
				}
				fail(v, v.pos, "%s, but it isn't proved that `%s` uses allocator `%s`%s", scope.purpose,
				     path_text(assertion.values[0]), path_text(assertion.values[1]), reason)
				return
			}
			if condition, _, is_kept := keeps_allocator(v, scope, assertion, value); is_kept && !proves(v, condition) {
				fail(v, v.pos, "%s, but it isn't proved that `%s` still uses the same allocator, `from` can say which one it uses",
				     scope.purpose, path_text(assertion.values[0]))
				return
			}
			if wanted.is_unnamed && !scope.keeps_kept {
				kept := Kept_Allocator{assertion = assertion, allocator = array_allocator(v, value)}
				is_missing, current := misses_allocator(v, value), scope_context(v, scope)
				if index := find_block(v, wanted.pointer, wanted.type); index >= 0 && !v.chunks[index].is_unnamed {
					if proves(v, uses_allocator(v, value, v.chunks[index].allocator, current)) {
						kept.known = v.chunks[index].allocator
					}
				} else if proves(v, is_null(v, wanted.pointer)) {
					if proves(v, make_not(v.solver, is_missing)) {
						kept.known = kept.allocator
					} else if proves(v, uses_allocator(v, value, current, current)) {
						kept.known = current
					}
				}
				append(&scope.kept, kept)
			}
			if proves(v, is_null(v, wanted.pointer)) {
				wanted.value = make_value(v, wanted.type, is_zero = true)
				append(&scope.owned, wanted)
				return true
			}
		} else if owns_nothing(v, scope, wanted, value, assertion) {
			return true
		}
		index := find_block(v, wanted.pointer, wanted.type, can_take = true)
		if index < 0 {
			fail(v, v.pos, "%s, but `%s` isn't proved%s", scope.purpose, describe_chunk(v, wanted),
			     explain_missing(v, .Block, wanted.pointer))
			return
		}
		block := v.chunks[index]
		if wanted.is_unnamed {
			if !block.is_unnamed && !block.is_field && block.allocator != v.stack {
				append(&v.origins, Origin{block.pointer, block.allocator})
			}
		} else if strings.has_prefix(wanted.type, DYNAMIC_ELEMENTS) { // already checked
			block.allocator = wanted.allocator
		} else if block.is_field || !proves(v, make_equal(v.solver, block.allocator, wanted.allocator)) {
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
			is_same_context := chunk.context_allocator == wanted.context_allocator || !contains_owns(chunk.predicate, is_dynamic = true)
			if !is_same_context && !proves(v, make_equal(v.solver, chunk.context_allocator, wanted.context_allocator)) {
				continue
			}
			for arg, j in chunk.args {
				if owns_arena(chunk.predicate.body, j, always = false) {
					append(&v.given, arg.term)
					append(&v.missing, arg.term)
				}
			}
			lose_chunk(v, i, scope.purpose)
			return true
		}
		inner := Scope{params = wanted.args, purpose = scope.purpose, context_allocator = wanted.context_allocator}
		return consume(v, &inner, wanted.predicate.body)
	case .In:
		value, allocator := eval_shared(v, scope, assertion) or_return
		path := assertion.values[0]
		check_shared(v, value, path.types[len(path.steps)], allocator, v.pos, scope.purpose) or_return
	case .Live:
		path := assertion.values[0]
		value := eval_path(v, scope, path) or_return
		if scope.callee != nil { // it's checked when only memory which the callee can't free is left
			append(&scope.live, Live_Argument{assertion, value})
			return true
		}
		describe_memory(v, scope, assertion) or_return
		if assertion.returned != nil {
			eval_path(v, scope, assertion.values[1]) or_return // reports when it can't be read
			append(&scope.returned, Live_Argument{assertion, value})
			return true
		}
		loan_count := len(v.loans)
		region := live_region(v, scope, assertion)
		for source in scope.sources {
			if source.region == region {
				check_loop_source(v, source) or_return
			}
		}
		check_region(v, value, path.types[len(path.steps)], region, assertion, scope.purpose) or_return
		if len(v.loans) > loan_count {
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
		append(&v.missing, wanted.allocator)
		lose_chunk(v, index, scope.purpose)
	}
	return true
}

// Pointers to memory of the type (or of all types when it's empty) which the predicate may own or share, except for those
// read from its memory.
predicate_pointers :: proc(v: ^Verifier, predicate: ^Predicate, args: []Value, type := "") -> []Term {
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
	// Elements of fixed arrays aren't known, see `Value`.
	collect_value :: proc(v: ^Verifier, pointers: ^[dynamic]Term, value: Value, value_type, type: string) {
		if _, kind := resolve_type(v.p, value_type); kind == .Struct {
			for field, i in struct_fields(v.p, value_type) {
				if i < len(value.fields) {
					collect_value(v, pointers, value.fields[i], field.type, type)
				}
			}
			return
		}
		memory := memory_type(v.p, value_type)
		pointer := data_pointer(value) if memory != "" else OPAQUE
		if pointer != OPAQUE && (type == "" || is_same_type(v.p, memory, type)) {
			append(pointers, pointer)
		}
	}
	collect :: proc(
		v: ^Verifier, pointers: ^[dynamic]Term, assertion: ^Assertion, args: []Value, type: string, depth: int,
	) {
		#partial switch assertion.kind {
		case .And, .Or:
			for part in assertion.parts {
				collect(v, pointers, part, args, type, depth)
			}
		case .Owns, .In:
			path := assertion.values[0]
			collect_value(v, pointers, eval_arg(v, args, path), path.types[len(path.steps)], type)
		case .Predicate:
			if depth == 0 {
				return // predicates can use each other forever
			}
			inner_args := make([]Value, len(assertion.values))
			for path, i in assertion.values {
				inner_args[i] = eval_arg(v, args, path)
			}
			collect(v, pointers, assertion.predicate.body, inner_args, type, depth - 1)
		}
	}
	pointers: [dynamic]Term
	collect(v, &pointers, predicate.body, args, type, 4)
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
	scope := Scope{params = chunk.args, context_allocator = chunk.context_allocator}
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

// Returns an index to `chunks`, -1 when the block isn't owned. Unfolds predicates and takes the field out of its block when
// the pointer is its address. Unless `can_split` is false, it splits the path when the pointer may be one of several known
// ones. Unless `is_whole` is false, all fields and elements of the result must be in it. With `can_take` also elements and parts
// of arrays can be taken out.
find_block :: proc(
	v: ^Verifier, pointer: Term, type: string, can_split := true, is_whole := true, can_take := false,
) -> int {
	search: for !v.stopped {
		for chunk, i in v.chunks {
			is_candidate := chunk.kind == .Block && is_same_type(v.p, chunk.type, type)
			if is_candidate && proves(v, make_equal(v.solver, chunk.pointer, pointer)) {
				return join_fields(v, i) if is_whole else i
			}
		}
		for chunk, i in v.chunks {
			if chunk.kind != .Predicate {
				continue
			}
			for candidate in predicate_pointers(v, chunk.predicate, chunk.args, type) {
				if !proves(v, make_equal(v.solver, candidate, pointer)) {
					continue
				}
				if !unfold(v, i) {
					return -1
				}
				continue search
			}
		}
		is_in_array := false
		for address in v.addresses {
			if !is_same_type(v.p, address.type, type) || !proves(v, make_equal(v.solver, address.pointer, pointer)) {
				continue
			}
			if address.field < 0 {
				if can_take && take_part(v, address, can_split) {
					continue search
				}
				is_in_array = true
				continue
			}
			index := find_block(v, address.base, address.struct_type, can_split, is_whole = false, can_take = can_take)
			if index < 0 || slice.contains(v.chunks[index].split, address.field) {
				continue
			}
			// The field gets its own block, so that it can be owned separately.
			block := v.chunks[index]
			part := block
			part.pointer, part.type, part.is_field, part.split = address.pointer, address.type, true, nil
			part.parts = nil
			part.value = {term = OPAQUE}
			if address.field < len(block.value.fields) {
				part.value = block.value.fields[address.field]
				block.value.fields = slice.clone(block.value.fields)
				block.value.fields[address.field] = {term = OPAQUE}
			}
			if part.value.term == OPAQUE && len(part.value.fields) == 0 {
				part.value = make_value(v, address.type) // the type of the field could be unknown
			}
			split := slice.clone_to_dynamic(block.split)
			append(&split, address.field)
			block.split = split[:]
			v.chunks[index] = block
			add_block(v, part)
			for &loan in v.loans {
				if slice.contains(loan.chunks, block.id) {
					loan.reach = join_reach(loan.reach, {chunks = {v.last_id}})
				}
			}
			continue search
		}
		if find_shared(v, pointer) >= 0 || !can_split || is_in_array {
			break
		}

		// It may still be one of several known pointers, try them one by one.
		for chunk in v.chunks {
			if chunk.kind == .Block {
				if is_same_type(v.p, chunk.type, type) && decide(v, make_equal(v.solver, chunk.pointer, pointer)) {
					continue search
				}
			}
			if chunk.kind != .Predicate {
				continue
			}
			for candidate in predicate_pointers(v, chunk.predicate, chunk.args, type) {
				if decide(v, make_equal(v.solver, candidate, pointer)) {
					continue search
				}
			}
		}
		break
	}
	return -1
}

// Returns an index to `chunks` of owned memory with elements when the pointer is known to be inside of it or at its start,
// otherwise -1. Some of its elements can be taken out, see `join_used_parts`. `fields` lead from there to the pointer. When the
// pointer is to a part, `offset` is where the part starts. Unfolds predicates.
find_owned_array :: proc(
	v: ^Verifier, pointer: Term, type: string,
) -> (index: int, fields: []Place_Field, offset: Term) {
	pointer, type := pointer, type
	offset = make_integer(v.solver, 0)
	search: for {
		if _, kind := resolve_type(v.p, type); kind == .Array {
			if index = find_block(v, pointer, type, can_split = false, is_whole = false); index >= 0 {
				return
			}
		}
		for address in v.addresses {
			if !is_same_type(v.p, address.type, type) || !proves(v, make_equal(v.solver, address.pointer, pointer)) {
				continue
			}
			if proves(v, is_null(v, pointer)) { // the base can be the same, so it could go on forever
				return -1, nil, offset
			}
			if !is_elements(address.type) { // a part has the same elements
				step := []Place_Field{{address.field, address.type, address.offset}}
				fields = slice.concatenate([][]Place_Field{step, fields})
			} else if len(fields) > 0 {
				fields[0].at = add_offset(v, fields[0].at, address.offset)
			} else {
				offset = add_offset(v, offset, address.offset)
			}
			pointer, type = address.base, address.struct_type
			continue search
		}
		return -1, nil, offset
	}
}

// Indices are in bounds, so the sum can't overflow.
add_offset :: proc(v: ^Verifier, index, offset: Term) -> Term {
	return OPAQUE if index == OPAQUE || offset == OPAQUE else make_add(v.solver, index, offset)
}

// Returns where pointers in the values are, if all of them are in shared memory.
shared_region :: proc(v: ^Verifier, values: []Value, type: string) -> (region: Term, ok: bool) {
	add_pointers :: proc(v: ^Verifier, reach: ^Reach, value: Value, type: string) -> bool {
		switch _, kind := resolve_type(v.p, type); kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
			return true
		case .Struct:
			fields := struct_fields(v.p, type)
			for field, i in fields {
				add_pointers(v, reach, value.fields[i] if i < len(value.fields) else {term = OPAQUE}, field.type) or_return
			}
			return len(fields) > 0
		case .Array:
			for element in value.fields {
				add_pointers(v, reach, element, element_type(v.p, type)) or_return
			}
			return value.term == ARRAY
		case .Pointer, .String, .Slice, .Dynamic:
			pointer := data_pointer(value)
			if pointer == OPAQUE {
				return false
			}
			if proves_no_memory(v, value) {
				return true
			}
			index := find_shared(v, pointer)
			if index >= 0 {
				reach^ = join_reach(reach^, reach_of(v, v.shared[index].allocator))
			}
			return index >= 0
		case .Unknown:
		}
		return false
	}
	reach: Reach
	for value in values {
		add_pointers(v, &reach, value, type) or_return
	}
	return region_of(v, reach), true
}

// Takes the element or the part with the address out of its array, so that it can be owned separately. Nothing changes when it
// isn't possible.
take_part :: proc(v: ^Verifier, address: Field_Address, can_split: bool) -> (ok: bool) {
	s := v.solver
	// Everything would be equal in a contradiction, so it could go on forever.
	if address.offset == OPAQUE || proves(v, FALSE) || proves(v, is_null(v, address.pointer)) {
		return
	}
	low, base, base_type := address.offset, address.base, address.struct_type
	outer: for _ in v.addresses { // a part of another part is taken directly from the array, unless the other one is a block
		for chunk in v.chunks {
			if chunk.kind == .Block && is_same_type(v.p, chunk.type, base_type) &&
			   proves(v, make_equal(s, chunk.pointer, base)) {
				break outer
			}
		}
		for other in v.addresses {
			if other.field < 0 && is_elements(other.type) && is_same_type(v.p, other.type, base_type) &&
			   proves(v, make_equal(s, other.pointer, base)) {
				low = add_offset(v, low, other.offset)
				base, base_type = other.base, other.struct_type
				continue outer
			}
		}
		break
	}
	index := find_block(v, base, base_type, can_split, is_whole = false, can_take = true)
	if index < 0 || low == OPAQUE {
		return
	}
	for part in v.chunks[index].parts { // an empty part would have no other elements in common
		if proves(v, make_equal(s, part.pointer, address.pointer)) {
			return
		}
	}
	high := make_add(s, low, address.length)
	index = join_parts(v, index, low, high)
	if index < 0 {
		return
	}
	id := v.chunks[index].id
	block := v.chunks[index]
	taken := Chunk{kind = .Block, pos = block.pos, pointer = address.pointer, allocator = block.allocator, type = address.type}
	taken.is_field, taken.is_unnamed = true, block.is_unnamed
	sources := [2]int{id, 0} // chunks which know something about the elements
	if !is_elements(address.type) {
		if tracks_elements(v, block.type) {
			element: int
			taken.value, element = take_element(v, index, low, v.pos) or_return
			index = chunk_index(v, id)
			elements := v.chunks[index].elements
			v.chunks[index].elements = slice.concatenate([][]Element{elements[:element], elements[element + 1:]})
		} else {
			field := Place_Field{-1, address.type, low}
			taken.value = read_fields(v, block.value, {field}, address.type, v.pos) or_return
		}
	} else {
		taken.value, taken.length = {term = ARRAY, fields = block.value.fields}, address.length
		if block.value.array != 0 {
			index = array_chunk(v, block.value) or_return
			sources[1] = v.chunks[index].id
		}
		if tracks_elements(v, address.type) {
			assume(v, make_not(s, make_less(s, address.length, make_integer(s, 0))))
			elements, ranges := cut_elements(v, index, low, high)
			for element in elements {
				moved := Element{make_subtract(s, element.index, low), element.value}
				taken.elements = slice.concatenate([][]Element{taken.elements, {moved}})
			}
			for range in ranges {
				moved := range
				moved.low, moved.high = make_subtract(s, range.low, low), make_subtract(s, range.high, low)
				taken.ranges = slice.concatenate([][]Element_Range{taken.ranges, {moved}})
			}
			taken.lost_ranges = v.chunks[index].lost_ranges
		}
	}
	index = chunk_index(v, id)
	parts := [][]Part{v.chunks[index].parts, {{address.pointer, address.type, low, high}}}
	v.chunks[index].parts = slice.concatenate(parts)
	add_block(v, taken)
	for &loan in v.loans {
		if slice.contains(loan.chunks, sources[0]) || slice.contains(loan.chunks, sources[1]) {
			loan.reach = join_reach(loan.reach, {chunks = {v.last_id}})
		}
	}
	return true
}

// Removes elements from `low` to `high` from the array and returns what was known about them, their indices stay. The bounds
// must be valid.
cut_elements :: proc(
	v: ^Verifier, array: int, low, high: Term,
) -> (elements: []Element, ranges: []Element_Range) {
	s := v.solver
	inside, outside: [dynamic]Element
	for element in v.chunks[array].elements {
		is_outside := decide(v, make_less(s, element.index, low)) || decide(v, make_not(s, make_less(s, element.index, high)))
		append(&outside if is_outside else &inside, element)
	}
	inside_ranges, outside_ranges: [dynamic]Element_Range
	for range in v.chunks[array].ranges {
		before, middle, after := range, range, range
		before.high, middle.low, middle.high, after.low = low, low, high, high
		has_low, has_high := make_not(s, make_less(s, low, range.low)), make_not(s, make_less(s, range.high, high))
		if !proves(v, make_and(s, has_low, has_high)) { // otherwise some of the results can be empty, which is fine
			if !decide(v, make_and(s, make_less(s, range.low, high), make_less(s, low, range.high))) {
				append(&outside_ranges, range)
				continue
			}
			if !decide(v, has_low) {
				before.high, middle.low = before.low, range.low
			}
			if !decide(v, has_high) {
				middle.high, after.low = range.high, after.high
			}
		}
		append(&inside_ranges, middle)
		for part in ([]Element_Range{before, after}) {
			if !proves(v, make_equal(s, part.low, part.high)) {
				append(&outside_ranges, part)
			}
		}
	}
	v.chunks[array].elements, v.chunks[array].ranges = outside[:], outside_ranges[:]
	return inside[:], inside_ranges[:]
}

// Returns parts between `low` and `high` to the array, or all of them without `high`. The result is the new index of the array,
// or -1 when some of them aren't owned. Parts of these parts can still be missing outside of the bounds.
join_parts :: proc(v: ^Verifier, index: int, low := OPAQUE, high := OPAQUE) -> int {
	s := v.solver
	index, id := index, v.chunks[index].id
	search: for {
		index = chunk_index(v, id)
		is_missing := false // the others are still returned
		for part, i in v.chunks[index].parts {
			is_element := !is_elements(part.type)
			if low != OPAQUE && high != OPAQUE {
				is_separate := make_or(s, make_not(s, make_less(s, low, part.high)), make_not(s, make_less(s, part.low, high)))
				is_separate = make_or(s, is_separate, make_not(s, make_less(s, low, high)))
				if proves(v, is_separate) || proves(v, make_not(s, make_less(s, part.low, part.high))) {
					continue
				}
			}
			part_index := find_block(v, part.pointer, part.type, can_split = false, is_whole = is_element)
			if part_index < 0 {
				if !is_element && proves(v, make_not(s, make_less(s, part.low, part.high))) {
					continue // it has no elements, so nothing is missing
				}
				is_missing = true
				index = chunk_index(v, id)
				continue
			}
			block := v.chunks[part_index]
			trace_chunk(v, "join", block)
			ordered_remove(&v.chunks, part_index)
			index = chunk_index(v, id)
			array := v.chunks[index]
			array.parts = slice.concatenate([][]Part{array.parts[:i], array.parts[i + 1:]})
			for inner in block.parts {
				moved := Part{inner.pointer, inner.type, make_add(s, inner.low, part.low), make_add(s, inner.high, part.low)}
				array.parts = slice.concatenate([][]Part{array.parts, {moved}})
			}
			v.chunks[index] = array

			joined := Reach{chunks = {id}}
			if is_element && !is_elements(array.type) {
				value, ok := change_element(v, array.value, part.type, part.low, block.value, v.pos, "")
				if !ok {
					return -1
				}
				v.chunks[chunk_index(v, id)].value = value
			} else {
				changed := array.value
				known := index // what knows something about the elements
				if is_element {
					changed = add_element(v, changed, part.type, block.value)
				} else if raw_data(changed.fields) != raw_data(block.value.fields) || len(changed.fields) != len(block.value.fields) {
					changed.fields = slice.concatenate([][]Value{changed.fields, block.value.fields})
				}
				if changed.array != 0 {
					array_index, ok := array_chunk(v, array.value)
					if !ok {
						return -1
					}
					known = array_index
					cut_elements(v, known, part.low, part.high)
					changed.array = new_array(v, v.arrays[abs(changed.array) - 1])
					v.chunks[known].array, v.chunks[known].value = changed.array, changed
					joined = {chunks = {id, v.chunks[known].id}}
				}
				if is_element && tracks_elements(v, array.type) {
					v.chunks[known].elements = slice.concatenate([][]Element{v.chunks[known].elements, {{part.low, block.value}}})
				}
				is_tracked := is_elements(array.type) || changed.array != 0
				for element in block.elements if is_tracked else nil {
					moved := Element{make_add(s, element.index, part.low), element.value}
					v.chunks[known].elements = slice.concatenate([][]Element{v.chunks[known].elements, {moved}})
				}
				for range in block.ranges if is_tracked else nil {
					moved := range
					moved.low = make_add(s, range.low, part.low)
					moved.high = part.high if range.high == block.length else make_add(s, range.high, part.low)
					v.chunks[known].ranges = slice.concatenate([][]Element_Range{v.chunks[known].ranges, {moved}})
				}
				if block.lost_ranges != "" {
					v.chunks[known].lost_ranges = block.lost_ranges
				}
				v.chunks[chunk_index(v, id)].value = changed
			}
			for &loan in v.loans {
				if lost, is_there := slice.linear_search(loan.chunks, block.id); is_there {
					loan.chunks = slice.concatenate([][]int{loan.chunks[:lost], loan.chunks[lost + 1:]})
					loan.reach = join_reach(loan.reach, joined)
				}
			}
			continue search
		}
		return -1 if is_missing else index
	}
}

// Returns everything to which `fields` from `find_owned_array` can lead, or the part from `offset` to `end` when there are none.
join_used_parts :: proc(v: ^Verifier, index: int, fields: []Place_Field, offset, end: Term) -> int {
	if len(v.chunks[index].parts) == 0 {
		return index
	}
	if len(fields) == 0 {
		return join_parts(v, index, offset, end)
	}
	at := fields[0].at
	return join_parts(v, index, at, add_offset(v, at, make_integer(v.solver, 1)))
}

// Returns all fields and parts to the block. The result is its new index, or -1 when some of them aren't owned.
join_fields :: proc(v: ^Verifier, index: int) -> int {
	index := index
	id := v.chunks[index].id
	search: for len(v.chunks[index].split) > 0 {
		block := v.chunks[index]
		for address in v.addresses {
			is_from := slice.contains(block.split, address.field) && is_same_type(v.p, address.struct_type, block.type)
			if !is_from || !proves(v, make_equal(v.solver, address.base, block.pointer)) {
				continue
			}
			part_index := find_block(v, address.pointer, address.type, can_split = false)
			if part_index < 0 {
				return -1
			}
			part := v.chunks[part_index]
			trace_chunk(v, "join", part)
			ordered_remove(&v.chunks, part_index)
			if address.field < len(block.value.fields) {
				block.value.fields = slice.clone(block.value.fields)
				block.value.fields[address.field] = part.value
			}
			position, _ := slice.linear_search(block.split, address.field)
			block.split = slice.concatenate([][]int{block.split[:position], block.split[position + 1:]})
			for &loan in v.loans {
				if lost, is_there := slice.linear_search(loan.chunks, part.id); is_there {
					loan.chunks = slice.concatenate([][]int{loan.chunks[:lost], loan.chunks[lost + 1:]})
					loan.reach = join_reach(loan.reach, {chunks = {id}})
				}
			}
			for chunk, i in v.chunks { // looking for the field could have moved it
				if chunk.id == id {
					index = i
				}
			}
			v.chunks[index] = block
			continue search
		}
		return -1
	}
	return join_parts(v, index) if len(v.chunks[index].parts) > 0 else index
}

// Says what happened to the memory and what is owned instead. `term` is a pointer, or an allocator of a missing arena.
explain_missing :: proc(v: ^Verifier, kind: Chunk_Kind, term: Term) -> string {
	mentions :: proc(v: ^Verifier, chunk: Chunk, kind: Chunk_Kind, term: Term) -> bool {
		switch chunk.kind {
		case .Block, .Shared:
			return kind != .Arena && proves(v, make_equal(v.solver, chunk.pointer, term))
		case .Arena:
			return kind == .Arena && proves(v, make_equal(v.solver, chunk.allocator, term))
		case .Elements:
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

	term := term
	for chunk in v.chunks { // the block may be owned without some field
		if kind == .Arena || term < 0 || len(chunk.split) == 0 || !proves(v, make_equal(v.solver, chunk.pointer, term)) {
			continue
		}
		for field in chunk.split {
			pointer := make_field(v.solver, chunk.pointer, field)
			is_owned := false
			for part in v.chunks {
				is_owned ||= part.kind == .Block && proves(v, make_equal(v.solver, part.pointer, pointer))
			}
			if !is_owned {
				term = pointer
			}
		}
		break
	}

	if kind != .Arena && term >= 0 && !proves(v, is_null(v, term)) { // likewise, without some elements
		at, type := term, ""
		climb: for _ in 0 ..= len(v.addresses) {
			for chunk in v.chunks {
				if len(chunk.parts) == 0 || !proves(v, make_equal(v.solver, chunk.pointer, at)) {
					continue
				}
				for part in chunk.parts {
					is_owned := false
					for other in v.chunks {
						is_owned ||= other.kind == .Block && other.pointer == part.pointer
					}
					if !is_owned {
						term = part.pointer
						break climb
					}
				}
			}
			for address in v.addresses {
				is_wanted := type == "" || is_same_type(v.p, address.type, type)
				if is_wanted && proves(v, make_equal(v.solver, address.pointer, at)) {
					at, type = address.base, address.struct_type
					continue climb
				}
			}
			break
		}
	}

	b := strings.builder_make()
	explain: for term >= 0 { // it's for structures and arrays, they can have several pointers
		#reverse for lost in v.lost {
			if mentions(v, lost.chunk, kind, term) {
				fmt.sbprintf(&b, "\n\tlost at %s: %s", position_text(v.p, lost.lost_pos), lost.reason)
				break explain
			}
		}
		for chunk in v.hidden {
			if mentions(v, chunk, kind, term) {
				fmt.sbprintf(&b, "\n\t`%s` is owned outside of the loop, but no invariant mentions it",
				             describe_chunk(v, chunk))
				break explain
			}
		}
		for address in v.addresses {
			if kind != .Arena && proves(v, make_equal(v.solver, address.pointer, term)) && !proves(v, is_null(v, term)) {
				term = address.base // the field could have been lost with the whole structure
				continue explain
			}
		}
		break
	}
	strings.write_string(&b, "\n\towned here: ")
	owns_something := false
	for chunk in v.chunks {
		if v.moved != 0 && chunk.pointer == v.moved {
			continue
		}
		text := describe_chunk(v, chunk)
		if text == "" { // known elements of a fixed array own nothing
			continue
		}
		separator := ", " if owns_something else ""
		fmt.sbprintf(&b, "%s`%s` (from %s)", separator, text, position_text(v.p, chunk.pos))
		owns_something = true
	}
	if !owns_something {
		strings.write_string(&b, "nothing")
	}
	is_first := true
	for chunk in v.shared {
		name := describe_term(v, chunk.pointer)
		is_global := chunk.allocator == v.forever && strings.has_prefix(name, "&")
		if chunk.allocator != v.static && !is_global && name != "?" && name != "nil" {
			strings.write_string(&b, "\n\tavailable here: " if is_first else ", ")
			fmt.sbprintf(&b, "`%s` (from %s)", describe_chunk(v, chunk), position_text(v.p, chunk.pos))
			is_first = false
		}
	}
	return strings.to_string(b)
}

describe_chunk :: proc(v: ^Verifier, chunk: Chunk) -> string {
	switch chunk.kind {
	case .Block:
		text := fmt.aprintf("owns %s", describe_term(v, chunk.pointer))
		if !chunk.is_unnamed && !chunk.is_field && chunk.allocator != v.stack {
			text = fmt.aprintf("%s from %s", text, describe_term(v, chunk.allocator))
		}
		for field, i in chunk.split {
			name := struct_fields(v.p, chunk.type)[field].name
			text = fmt.aprintf("%s%s.%s", text, " without " if i == 0 else ", ", name)
		}
		for part, i in chunk.parts {
			low, high := describe_number(v, part.low), describe_number(v, part.high)
			range := fmt.aprintf("%s:%s", low, high) if is_elements(part.type) else low
			text = fmt.aprintf("%s%s[%s]", text, " without " if i == 0 else ", ", range)
		}
		text = strings.concatenate({text, describe_ranges(v, chunk, describe_term(v, chunk.pointer))})
		return text
	case .Shared:
		pointer := describe_term(v, chunk.pointer)
		if chunk.allocator == v.static || is_region(v, chunk.allocator) {
			index, is_param := slice.linear_search(v.regions, chunk.allocator)
			if is_param && chunk.allocator != v.live {
				place := v.places[index]
				param := v.procedure.params[place.param]
				name := place.name
				for local in v.locals {
					if local.name == param.name && local.entity != param.entity {
						name = fmt.aprintf("param(%s)%s", param.name, place.name[len(param.name):])
						break
					}
				}
				return fmt.aprintf("%s via old(%s)" if place.assertion != nil else "%s via %s", pointer, name)
			}
			return fmt.aprintf("live %s", pointer)
		}
		if chunk.allocator == v.forever {
			return fmt.aprintf("%s is never freed", pointer)
		}
		return fmt.aprintf("%s in %s", pointer, describe_term(v, chunk.allocator))
	case .Arena:
		return fmt.aprintf("arena(%s)", describe_term(v, chunk.allocator))
	case .Elements:
		return strings.trim_prefix(describe_ranges(v, chunk, describe_array(v, chunk.array)), ", ")
	case .Predicate:
	}
	if chunk.predicate.name == "" {
		rename :: proc(v: ^Verifier, args: []Value, assertion: ^Assertion) -> ^Assertion {
			copy := new_clone(assertion^)
			copy.parts, copy.values = slice.clone(assertion.parts), slice.clone(assertion.values)
			for &part in copy.parts {
				part = rename(v, args, part)
			}
			for bound in ([]^^Path{&copy.low, &copy.high}) {
				if bound^ == nil || bound^.root != .Param || bound^.index == 0 {
					continue
				}
				bound^ = new_clone(bound^^)
				arg := args[bound^.index]
				bound^.name = describe_term(v, data_pointer(arg)) if bound^.is_length else describe_number(v, arg.term)
			}
			for &path in copy.values {
				if path.root != .Param {
					continue
				}
				arg := args[path.index]
				if path.index > 0 && len(path.steps) == 0 && is_integer(v.p, path.types[0]) {
					path.name = describe_number(v, arg.term)
					continue
				}
				path.name = describe_term(v, data_pointer(arg)) if path.index > 0 || arg.term != OPAQUE || len(arg.fields) == 2 else "x"
				for block in v.chunks[:] if path.name == "x" && len(arg.fields) > 0 else nil { // a structure
					for element in block.elements {
						if raw_data(element.value.fields) == raw_data(arg.fields) {
							name := describe_array(v, block.array) if block.kind == .Elements else describe_term(v, block.pointer)
							path.name = fmt.aprintf("%s[%s]", name, describe_number(v, element.index))
						}
					}
				}
			}
			return copy
		}
		text := assertion_text(rename(v, chunk.args, chunk.predicate.body))
		return fmt.aprintf("(%s)", text) if len(chunk.predicate.body.parts) > 0 else text
	}
	args := make([]string, len(chunk.args))
	for arg, i in chunk.args {
		args[i] = "?"
		if _, kind := resolve_type(v.p, chunk.predicate.params[i].type); kind != .Struct && kind != .Array {
			args[i] = describe_term(v, data_pointer(arg))
			continue
		}
		#reverse for local in v.locals {
			if len(arg.fields) > 0 && raw_data(local.value.fields) == raw_data(arg.fields) {
				args[i] = local.name
				break
			}
		}
	}
	return fmt.aprintf("%s(%s)", chunk.predicate.name, strings.join(args, ", "))
}

// Returns ranges of elements which are owned, each of them begins with a comma.
describe_ranges :: proc(v: ^Verifier, chunk: Chunk, name: string) -> string {
	b := strings.builder_make()
	for range in chunk.ranges {
		if range.holds.predicate != nil {
			fmt.sbprintf(&b, ", each x in %s[%s:%s]: %s", name, describe_number(v, range.low), describe_number(v, range.high),
			             describe_chunk(v, range.holds))
		}
	}
	return strings.to_string(b)
}

// Finds a name of the fixed array with the number from `Value.array`.
describe_array :: proc(v: ^Verifier, array: int, depth := 4) -> string {
	find_steps :: proc(v: ^Verifier, value: Value, type: string, array: int) -> (steps: string, ok: bool) {
		if value.array == array {
			return "", true
		}
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				if inner, found := find_steps(v, value.fields[i], field.type, array); found {
					return strings.concatenate({".", field.name, inner}), true
				}
			}
		}
		return
	}
	if depth == 0 {
		return "?"
	}
	#reverse for local in v.locals {
		if steps, found := find_steps(v, local.value, local.type, array); found {
			return strings.concatenate({local.name, steps})
		}
	}
	in_chunk :: proc(v: ^Verifier, chunk: Chunk, array, depth: int) -> string {
		if steps, found := find_steps(v, chunk.value, chunk.type, array); found && chunk.kind == .Block {
			if base := describe_term(v, chunk.pointer, depth - 1); base != "?" {
				return strings.concatenate({strings.trim_prefix(base, "&"), steps})
			}
		}
		for element in chunk.elements {
			steps := find_steps(v, element.value, element_type(v.p, chunk.type), array) or_continue
			base := describe_array(v, chunk.array, depth - 1) if chunk.kind == .Elements else describe_term(v, chunk.pointer, depth - 1)
			if base != "?" {
				return fmt.aprintf("%s[%s]%s", base, describe_number(v, element.index, depth - 1), steps)
			}
		}
		return ""
	}
	for chunk in v.chunks {
		if text := in_chunk(v, chunk, array, depth); text != "" {
			return text
		}
	}
	#reverse for chunk in v.lost {
		if text := in_chunk(v, chunk, array, depth); text != "" {
			return text
		}
	}
	return "?"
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
	find_steps :: proc(
		v: ^Verifier, value: Value, type: string, term: Term, in_arrays := true,
	) -> (steps: string, ok: bool) {
		_, kind := resolve_type(v.p, type)
		if kind == .Array {
			for element in value.fields if in_arrays else nil {
				if inner, found := find_steps(v, element, element_type(v.p, type), term); found {
					return strings.concatenate({"[_]", inner}), true
				}
			}
			return
		}
		if kind != .Struct {
			return "", data_pointer(value) == term
		}
		for field, i in struct_fields(v.p, type) {
			if i < len(value.fields) {
				if inner, found := find_steps(v, value.fields[i], field.type, term, in_arrays); found {
					return strings.concatenate({".", field.name, inner}), true
				}
			}
		}
		return
	}
	in_block :: proc(v: ^Verifier, block: Chunk, term: Term, depth: int) -> string {
		if block.kind != .Block && block.kind != .Elements {
			return ""
		}
		for element in block.elements {
			inner := find_steps(v, element.value, element_type(v.p, block.type), term) or_continue
			base := describe_array(v, block.array, depth - 1) if block.kind == .Elements else describe_term(v, block.pointer, depth - 1)
			if base != "?" {
				return fmt.aprintf("%s[%s]%s", base, describe_number(v, element.index, depth - 1), inner)
			}
		}
		if block.kind == .Elements {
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
	for param, i in v.procedure.params {
		if is_context(param) && i < len(v.params) && v.params[i].term == term {
			return param.name
		}
	}
	for local in v.locals {
		if local.pointer == term && local.entity >= 0 {
			return strings.concatenate({"&", local.name})
		}
	}
	for global in v.globals {
		if global.pointer == term {
			return strings.concatenate({"&", v.p.semantics.entities[global.entity].name})
		}
	}
	for in_arrays in ([]bool{false, true}) { // names of elements say less
		for chunk in v.chunks { // their indices are known
			if in_arrays && chunk.kind == .Elements {
				if text := in_block(v, chunk, term, depth); text != "" {
					return text
				}
			}
		}
		#reverse for local in v.locals {
			if steps, found := find_steps(v, local.value, local.type, term, in_arrays); found {
				return strings.concatenate({local.name, steps})
			}
		}
	}
	for local in v.locals { // literals which no variable refers to
		if local.pointer == term {
			return strings.concatenate({"&", local.name})
		}
	}
	for address in v.addresses {
		if address.pointer == term {
			if address.field < 0 {
				return address.text
			}
			base := describe_term(v, address.base, depth - 1)
			field := struct_fields(v.p, address.struct_type)[address.field].name
			return fmt.aprintf("&%s.%s", strings.trim_prefix(base, "&"), field) if base != "?" else "?"
		}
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

// An index or a length.
describe_number :: proc(v: ^Verifier, term: Term, depth := 4) -> string {
	find_number :: proc(v: ^Verifier, value: Value, type: string, term: Term, name: string) -> string {
		#partial switch _, kind := resolve_type(v.p, type); kind {
		case .Number:
			return name if value.term == term else ""
		case .Slice, .Dynamic, .String:
			return fmt.aprintf("len(%s)", name) if len(value.fields) > 1 && value.fields[1].term == term else ""
		case .Struct:
			for field, i in struct_fields(v.p, type) {
				if i < len(value.fields) {
					text := find_number(v, value.fields[i], field.type, term, strings.concatenate({name, ".", field.name}))
					if text != "" {
						return text
					}
				}
			}
		}
		return ""
	}
	if term == OPAQUE || depth == 0 {
		return "?"
	}
	info := v.solver.terms[term]
	if info.kind == .Constant {
		return fmt.aprint(info.value)
	}
	if v.names != nil {
		if name, is_known := v.names[term]; is_known {
			return name.text
		}
	} else {
		#reverse for local in v.locals {
			if text := find_number(v, local.value, local.type, term, local.name); text != "" {
				return text
			}
		}
		for chunk in v.chunks {
			if chunk.kind == .Block && !is_elements(chunk.type) {
				name := describe_term(v, chunk.pointer, depth - 1)
				name = name[1:] if strings.has_prefix(name, "&") else strings.concatenate({name, "^"})
				if text := find_number(v, chunk.value, chunk.type, term, name); text != "" && name != "?^" {
					return text
				}
			}
		}
	}
	for position in v.positions {
		if position.term == term {
			return position.name
		}
	}
	a, b := info.args[0], info.args[1]
	#partial switch info.kind {
	case .Add:
		if constant := v.solver.terms[b]; constant.kind == .Constant && constant.value < 0 {
			return fmt.aprintf("%s - %d", describe_number(v, a, depth), -constant.value)
		}
		return fmt.aprintf("%s + %s", describe_number(v, a, depth), describe_number(v, b, depth))
	case .Subtract:
		return fmt.aprintf("%s - %s", describe_number(v, a, depth), describe_number(v, b, depth))
	}
	return "?" if v.names == nil else describe_term(v, term)
}

path_text :: proc(path: Path) -> string {
	if path.is_length {
		inner := path
		inner.is_length = false
		return fmt.aprintf("len(%s)", path_text(inner))
	}
	b := strings.builder_make()
	if path.is_old {
		strings.write_string(&b, "old(")
	}
	switch path.qualifier {
	case .None:
		strings.write_string(&b, path.name)
	case .Param:
		fmt.sbprintf(&b, "param(%s)", path.name)
	case .Result:
		fmt.sbprintf(&b, "return(%s)", path.name)
	case .Index:
		fmt.sbprintf(&b, "index(%s)", path.name)
	}
	for step in path.steps {
		if step != "^" {
			strings.write_string(&b, ".")
		}
		strings.write_string(&b, step)
	}
	if path.is_old {
		strings.write_string(&b, ")")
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
			return fmt.aprintf("%s via %s", path_text(values[0]), path_text(values[1]))
		}
		return fmt.aprintf("live %s", path_text(values[0]))
	case .Equal:
		return fmt.aprintf("%s == %s", path_text(values[0]), path_text(values[1]))
	case .Not_Equal:
		return fmt.aprintf("%s != %s", path_text(values[0]), path_text(values[1]))
	case .Less:
		return fmt.aprintf("%s < %s", path_text(values[0]), path_text(values[1]))
	case .Less_Equal:
		return fmt.aprintf("%s <= %s", path_text(values[0]), path_text(values[1]))
	case .Greater:
		return fmt.aprintf("%s > %s", path_text(values[0]), path_text(values[1]))
	case .Greater_Equal:
		return fmt.aprintf("%s >= %s", path_text(values[0]), path_text(values[1]))
	case .True:
		return path_text(values[0])
	case .False:
		return fmt.aprintf("!%s", path_text(values[0]))
	case .Arena:
		return fmt.aprintf("arena(%s)", list(values))
	case .Predicate:
		return fmt.aprintf("%s(%s)", assertion.predicate_name, list(values))
	case .Each:
		body := assertion_text(assertion.parts[0])
		if assertion.parts[0].kind == .And || assertion.parts[0].kind == .Or {
			body = strings.concatenate({"(", body, ")"})
		}
		array := path_text(values[0])
		if assertion.low != nil || assertion.high != nil {
			low := path_text(assertion.low^) if assertion.low != nil else ""
			high := path_text(assertion.high^) if assertion.high != nil else ""
			array = fmt.aprintf("%s[%s:%s]", array, low, high)
		}
		return fmt.aprintf("each %s in %s: %s", assertion.element_name, array, body)
	case .And, .Or:
		if assertion.is_implication {
			last := len(assertion.parts) - 1
			conditions := make([]string, last)
			for part, i in assertion.parts[:last] {
				condition := part^
				condition.kind, _ = opposite_kind(part.kind)
				conditions[i] = assertion_text(&condition)
			}
			return fmt.aprintf("%s ==> %s", strings.join(conditions, " and "), assertion_text(assertion.parts[last]))
		}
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
