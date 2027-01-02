package odin_prove

import "base:runtime"
import "core:fmt"
import "core:mem/virtual"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:path/filepath"
import "core:slice"
import "core:strconv"
import "core:strings"

MAX_PATHS :: 10_000
MAX_PATHS_WITH_ERROR :: 50 // looking for more errors could take long

Verifier :: struct {
	p:           ^Program,
	solver:      ^Solver,
	allocator:   runtime.Allocator, // for everything which outlives a path
	procedure:   ^Procedure,
	steps:       [dynamic]Step, // the path repeats these answers, then it adds new ones
	stopped:     bool, // the procedure can't be verified, the reason was reported
	checkpoints: [dynamic]Checkpoint, // of the procedure, in the order in which they were reached
	tracked:     [dynamic]string, // types of elements which are owned in contracts or invariants of the procedure or in its callees
	owned_types: [dynamic]string, // types of memory for which there is `owns` in them, or `#no_alias` in called procedures
	using state: State,

	changed:      [dynamic]Changed_Variable, // of the procedure
	is_restarted: bool, // `changed` was extended, so all paths must be searched again

	is_output_traced:   bool, // of the procedure
	are_queries_traced: bool, // likewise
	path_count:         int,
	names:              map[Term]Name, // only while the trace is being printed
}

// The loop can change pointers in the variable whose address is used.
Changed_Variable :: struct {
	loop:   ^ast.Stmt,
	entity: int,
}

// An access through a pointer, an index or a call of a `trusted proc`.
Checkpoint :: struct {
	expr:     ^ast.Expr,
	can_pass: bool, // on some path it wasn't proved that the program ends there
}

Flow_Kind :: enum {
	Next,
	Break,
	Continue,
	Fallthrough,
	Return,
}

// How a statement was left.
Flow :: struct {
	kind:    Flow_Kind,
	label:   string, // of `break` and `continue`, empty for the innermost loop or `switch`
	results: []Value, // of `return`
}

// Memory or a variable.
Place :: struct {
	entity:      int, // -1 for memory
	pointer:     Term,
	type:        string, // of the memory, for elements of a slice it's from `memory_type`
	fields:      []Place_Field, // they lead from the memory or the variable to the place
	expr:        ^ast.Expr, // nil for `_`
	is_iterated: bool, // a loop goes through `expr` and the place is its element
}

Place_Field :: struct {
	index: int, // -1 for an element of an array
	type:  string,
	at:    Term, // of an element, its index, `OPAQUE` when it isn't known
}

// Verifies bodies of all procedures which were bound without errors. Returns false when the solver failed.
verify :: proc(p: ^Program) -> (ok: bool) {
	arena: virtual.Arena
	if virtual.arena_init_growing(&arena) != nil {
		fmt.eprintln("Cannot allocate memory")
		return false
	}
	defer virtual.arena_destroy(&arena)

	v := &Verifier{p = p, allocator = context.allocator}
	v.solver = start_solver() or_return
	if p.trace.queries.procedure != nil {
		fmt.wprintf(p.trace.queries, SOLVER_OPTIONS, RLIMIT, TIMEOUT_MS)
	}
	defer stop_solver(v.solver)
	v.steps = make([dynamic]Step)
	v.checkpoints = make([dynamic]Checkpoint)
	v.changed = make([dynamic]Changed_Variable)
	v.tracked = make([dynamic]string)
	v.owned_types = make([dynamic]string)
	tracked_predicates := make([dynamic]^Predicate)
	track :: proc(v: ^Verifier, visited: ^[dynamic]^Predicate, assertion: ^Assertion) {
		for part in assertion.parts {
			track(v, visited, part)
		}
		if assertion.kind == .Predicate && !slice.contains(visited[:], assertion.predicate) {
			append(visited, assertion.predicate)
			track(v, visited, assertion.predicate.body)
		}
		if assertion.owns_elements {
			array := assertion.values[0]
			type := array.types[len(array.steps)]
			_, kind := resolve_type(v.p, type)
			append(&v.tracked, type if kind == .Array else element_type(v.p, type))
		}
		if assertion.kind == .Owns {
			path := assertion.values[0]
			append(&v.owned_types, memory_type(v.p, path.types[len(path.steps)]))
		}
	}
	// Finds arrays whose elements or parts can be taken out by `owns` from contracts.
	track_taken :: proc(v: ^Verifier) {
		can_take :: proc(v: ^Verifier, type: string) -> bool {
			for owned in v.owned_types {
				if is_same_type(v.p, owned, type) {
					return true
				}
			}
			if _, kind := resolve_type(v.p, type); kind == .Struct {
				for field in struct_fields(v.p, type) {
					if can_take(v, field.type) {
						return true
					}
				}
			}
			return false
		}
		track_array :: proc(v: ^Verifier, type: string) {
			if array := array_type(v.p, type); array != "" {
				append(&v.tracked, array)
			} else {
				append(&v.tracked, element_type(v.p, indexed_type(v.p, type)))
			}
		}
		visitor := ast.Visitor {
			visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				v := (^Verifier)(visitor.data)
				types := v.procedure.types
				#partial switch n in node.derived {
				case ^ast.Proc_Lit:
					return nil if n != v.procedure.lit else visitor
				case ^ast.Unary_Expr:
					if n.op.kind != .And || n.expr not_in types || !can_take(v, types[n.expr]) {
						break
					}
					expr := n.expr
					for expr != nil {
						#partial switch e in expr.derived_expr {
						case ^ast.Paren_Expr:
							expr = e.expr
							continue
						case ^ast.Selector_Expr:
							expr = e.expr if e.expr in types && pointed_type(v.p, types[e.expr]) == "" else nil
							continue
						case ^ast.Index_Expr:
							track_array(v, types[e.expr])
							expr = e.expr if pointed_type(v.p, types[e.expr]) == "" else nil
							continue
						}
						break
					}
				case ^ast.Slice_Expr:
					array := array_type(v.p, types[n.expr])
					element := element_type(v.p, array) if array != "" else ""
					for tracked in v.tracked[:] if array != "" else nil {
						if is_same_type(v.p, tracked, element) {
							append(&v.tracked, array)
							break
						}
					}
				case ^ast.Range_Stmt:
					if len(n.vals) == 0 || n.expr not_in types {
						break
					}
					if _, is_reference := n.vals[0].derived_expr.(^ast.Unary_Expr); !is_reference {
						break
					}
					type := indexed_type(v.p, types[n.expr])
					if can_take(v, element_type(v.p, type)) {
						track_array(v, type)
					}
				}
				return visitor
			},
			data = v,
		}
		ast.walk(&visitor, v.procedure.lit)
	}

	for procedure in p.procs {
		is_trusted := procedure.proof != nil && procedure.proof.trusted
		if procedure.failed || procedure.lit.body == nil && !is_trusted {
			continue
		}
		v.procedure = procedure
		p.instance = procedure.instance
		v.stopped = false
		clear(&v.steps)
		clear(&v.checkpoints)
		clear(&v.changed)
		clear(&v.tracked)
		clear(&v.owned_types)
		clear(&tracked_predicates)
		for contract in procedure.proof.contracts if procedure.proof != nil else nil {
			track(v, &tracked_predicates, contract.assertion)
		}
		for loop in procedure.proof.loops if procedure.proof != nil else nil {
			for invariant in loop.invariants {
				track(v, &tracked_predicates, invariant)
			}
		}
		for _, call in procedure.calls {
			for contract in call.callee.proof.contracts if call.callee.proof != nil else nil {
				track(v, &tracked_predicates, contract.assertion)
			}
			for param in call.callee.params if call.callee.builtin == .None else nil {
				if param.no_alias {
					append(&v.owned_types, memory_type(p, param.type))
				}
			}
		}
		if !is_trusted {
			track_taken(v)
		}
		diagnostic_count := len(p.diagnostics)
		reset_solver(v.solver)
		is_traced := p.trace.procedure == "" || p.trace.procedure == procedure.name
		v.is_output_traced = is_traced && p.trace.output.procedure != nil
		v.are_queries_traced = is_traced && p.trace.queries.procedure != nil
		for v.path_count = 1;; v.path_count += 1 {
			v.state = {}
			rewind_symbols(v.solver)
			{
				context.allocator = virtual.arena_allocator(&arena)
				if v.path_count == 1 {
					types := strings.concatenate({" with ", procedure.instance.text}) if procedure.instance != nil else ""
					trace(v, "%s in %s%s", procedure.name, filepath.base(procedure.file.fullpath), types, is_heading = true)
					trace(v, "path 1", is_heading = true)
				}
				if execute_path(v) {
					trace(v, "the path is proved")
				} else {
					trace(v, "the path ends")
				}
				free_all(context.allocator)
			}
			if v.solver.failed {
				return false
			}
			if v.is_restarted {
				v.is_restarted, v.stopped, procedure.failed = false, false, false
				resize(&p.diagnostics, diagnostic_count)
				clear(&v.steps)
				clear(&v.checkpoints)
				v.path_count = 0
				continue
			}
			for len(v.steps) > 0 && !v.steps[len(v.steps) - 1].is_split {
				pop(&v.steps)
			}
			if len(v.steps) == 0 || v.stopped {
				break
			}
			if v.path_count >= MAX_PATHS_WITH_ERROR && procedure.failed {
				break
			}
			v.steps[len(v.steps) - 1] = {answer = false}
			if v.path_count == MAX_PATHS {
				v.state = {}
				stop_unsupported(v, procedure.lit.pos, "a procedure with more than %d paths", MAX_PATHS)
				break
			}
		}

		others := ", others were skipped" if len(v.steps) > 0 else ""
		v.state = {} // its memory was freed
		clear(&v.steps)
		trace(v, "%d paths searched%s", v.path_count, others, is_heading = true)

		// Paths which ended with an error could have reached the expression too.
		if !procedure.failed {
			for checkpoint in v.checkpoints {
				if checkpoint.can_pass {
					continue
				}
				text := expr_text(v, checkpoint.expr)
				#partial switch e in checkpoint.expr.derived_expr {
				case ^ast.Call_Expr:
					#partial switch procedure.calls[e].callee.builtin {
					case .Pop:
						add_diagnostic(v, .Error, e.pos, "`%s` always fails, because the array is empty", text)
						continue
					case .Assert:
						add_diagnostic(v, .Error, e.pos, "`%s` always fails", text)
						continue
					case .Remove, .Remove_Range, .Inject:
						add_diagnostic(v, .Error, e.pos, "`%s` is always out of bounds", text)
						continue
					}
					add_diagnostic(v, .Error, e.pos,
					               "`%s` can never return, because `ensures` of `%s` contradict what is known here", text,
					               procedure.calls[e].callee.name)
				case ^ast.Index_Expr, ^ast.Slice_Expr:
					add_diagnostic(v, .Error, checkpoint.expr.pos, "`%s` is always out of bounds", text)
				case:
					add_diagnostic(v, .Error, checkpoint.expr.pos, "`%s` always accesses memory through `nil`", text)
				}
			}
		}
	}
	return true
}

// Only contracts are checked for a `trusted proc`.
execute_path :: proc(v: ^Verifier) -> (ok: bool) {
	procedure := v.procedure
	lit := procedure.lit
	contracts := procedure.proof.contracts if procedure.proof != nil else nil
	is_trusted := procedure.proof != nil && procedure.proof.trusted
	v.pos = lit.pos
	v.static, v.live = make_symbol(v.solver, .Int), make_symbol(v.solver, .Int)
	v.stack, v.forever = make_symbol(v.solver, .Int), make_symbol(v.solver, .Int)
	append(&v.allocators, v.static, v.live, v.stack, v.forever)
	v.params = make([]Value, len(procedure.params))
	for param, i in procedure.params {
		if param.is_constant {
			v.params[i] = constant_param(v, param)
			continue
		}
		if _, kind := resolve_type(v.p, param.type); !is_trusted && kind == .Unknown && param.type != "Source_Code_Location" {
			stop_unsupported(v, lit.pos, "parameter `%s` with type `%s`", param.name, param.type)
			return
		}
		v.params[i] = make_value(v, param.type)
		if param.name != "" && !is_context(param) {
			add_local(v, param.entity, v.params[i])
		}
		if _, kind := resolve_type(v.p, param.type); kind == .Allocator && !requires_arena(procedure, i) &&
		   !can_be_arena(procedure, i) {
			append(&v.allocators, v.params[i].term)
		}
	}
	for param, i in procedure.params {
		if is_context(param) {
			v.contexts = v.params[i:]
			break
		}
	}
	v.places = live_places(v.p, procedure)
	v.regions = make([]Term, len(v.places))
	for &region in v.regions {
		region = v.live
		if len(v.places) > 1 {
			region = make_symbol(v.solver, .Int)
			append(&v.allocators, region)
		}
	}
	if len(contracts) > 0 {
		if v.step == len(v.steps) { // on the first path
			pos := contracts[0].pos
			possibility := find_state(v, v.state, contracts)
			trace(v, "check: requirements can hold: %v", possibility)
			switch possibility {
			case .Impossible:
				add_diagnostic(v, .Error, pos, "requirements of `%s` contradict each other, so it can never be called",
				               procedure.name)
			case .Unknown:
				add_diagnostic(v, .Unproved, pos, "it isn't known whether requirements of `%s` can hold", procedure.name)
			case .Possible:
				if !is_trusted {
					break
				}
				#partial switch find_state(v, v.state, contracts, with_ensures = true) {
				case .Impossible:
					add_diagnostic(v, .Error, pos,
					               "`ensures` of `%s` can never hold, so everything after its call would be accepted",
					               procedure.name)
				case .Unknown:
					add_diagnostic(v, .Unproved, pos, "it isn't known whether `ensures` of `%s` can hold", procedure.name)
				}
			}
			append(&v.steps, Step{answer = possibility != .Impossible})
		}
		v.step += 1
		if !v.steps[v.step - 1].answer {
			return
		}
	}
	if is_trusted {
		return
	}
	for result in procedure.results {
		if result.name != "" {
			value := make_value(v, result.type, is_zero = true)
			if result.default != nil {
				value = default_value(v, procedure.file, result)
			}
			add_local(v, result.entity, value)
		}
	}

	for place, i in v.places {
		add_shared(v, live_value(v, procedure, v.params, place), place.type, v.regions[i], lit.pos)
	}
	scope := Scope{params = v.params, at_start = true}
	for contract in contracts {
		if contract.kind != .Ensures {
			trace(v, "assume: `%s` requires `%s`", procedure.name, assertion_text(contract.assertion))
			produce(v, &scope, contract.assertion) or_return
		}
	}
	v.old = new_clone(scope)
	flow := exec_stmt(v, lit.body) or_return
	if flow.kind != .Return {
		v.pos = lit.body.end
		v.pos.offset -= 1
		v.pos.column -= 1
		flow.results = named_results(v)
	}
	end_locals(v, 0) or_return
	scope = {params = v.params, results = flow.results, old = v.old, kept = scope.kept, keeps_kept = true}
	scope.has_returned, v.is_ending = procedure.returns_memory, procedure.returns_memory
	first_lost := len(v.lost)
	for contract in contracts {
		if contract.kind != .Requires {
			v.unfoldings = 0
			scope.purpose = fmt.aprintf("`%s` ensures `%s`", procedure.name, assertion_text(contract.assertion))
			trace(v, "check: %s", scope.purpose)
			consume(v, &scope, contract.assertion) or_return
		}
	}
	if len(scope.returned) == 0 {
		return true
	}

	// The memory is whole again, but divided in the same way as `ensures` describe it.
	restored: [dynamic]Chunk
	for lost in v.lost[first_lost:] {
		if lost.kind == .Shared {
			continue
		}
		chunk := lost.chunk
		ranges: [dynamic]Element_Range // the caller doesn't know about the others, so it could free memory of their elements
		for range in chunk.ranges {
			if range.holds.predicate == nil {
				append(&ranges, range)
			}
		}
		for given in scope.given_ranges {
			if given.array == chunk.id {
				append(&ranges, given.range)
			}
		}
		chunk.ranges = ranges[:]
		append(&restored, chunk)
	}
	for &chunk in v.chunks { // the same array can be also in `restored`
		if chunk.kind == .Elements {
			chunk.ranges = nil
		}
	}
	append(&v.chunks, ..restored[:])
	regions := make([]Term, len(scope.returned)) // all of them first, because looking for memory can unfold predicates
	for returned, i in scope.returned {
		regions[i] = region_of(v, returned_reach(v, &scope, returned.assertion) or_return)
	}
	for returned, i in scope.returned {
		v.unfoldings = 0
		path := returned.assertion.values[0]
		text := assertion_text(returned.assertion)
		purpose := fmt.aprintf("`%s` ensures `%s`", procedure.name, text)
		trace(v, "check: `%s` in the returned memory", text)
		reach := value_reach(v, returned.value, path.types[len(path.steps)], v.pos, purpose) or_return
		if is_part_of(v, region_of(v, reach), regions[i]) {
			continue
		}
		allowed := reach_of(v, regions[i])
		others := strings.builder_make()
		for chunk in v.chunks {
			if slice.contains(reach.chunks, chunk.id) && !slice.contains(allowed.chunks, chunk.id) {
				fmt.sbprintf(&others, "%s`%s`", ", " if len(others.buf) > 0 else "", describe_chunk(v, chunk))
			}
		}
		for allocator in reach.allocators {
			if !is_part_of(v, allocator, regions[i]) {
				name := describe_term(v, allocator)
				fmt.sbprintf(&others, "%s%s", ", " if len(others.buf) > 0 else "", "other shared memory" if name == "?" else
				             fmt.aprintf("memory from `%s`", name))
			}
		}
		fail(v, v.pos, "%s, but it isn't proved\n\tit can be in memory which no `ensures` returns in `%s`: %s", purpose,
		     path_text(returned.assertion.values[1]), strings.to_string(others))
		return
	}
	return true
}

// Unnamed results are missing values.
named_results :: proc(v: ^Verifier) -> []Value {
	results := make([]Value, len(v.procedure.results))
	for result, i in v.procedure.results {
		results[i] = {term = OPAQUE}
		if result.name != "" {
			local := find_local(v, result.entity)
			index := find_variable(v, local)
			results[i] = local.value if local.pointer == OPAQUE else v.chunks[index].value if index >= 0 else make_value(v, result.type)
		}
	}
	return results
}

// Whether contracts may require `arena` of the parameter. If not, the procedure can only use the allocator.
requires_arena :: proc(procedure: ^Procedure, param: int) -> bool {
	contracts := procedure.proof.contracts if procedure.proof != nil else nil
	for contract in contracts {
		if contract.kind != .Ensures && owns_arena(contract.assertion, param, always = false) {
			return true
		}
	}
	return false
}

find_local :: proc(v: ^Verifier, entity: int) -> ^Local {
	#reverse for &local in v.locals {
		if local.entity == entity {
			return &local
		}
	}
	unreachable()
}

// The entity must be a local variable.
add_local :: proc(v: ^Verifier, entity: int, value: Value) {
	name, type := v.p.semantics.entities[entity].name, v.p.semantics.types[v.p.semantics.entities[entity].type]
	if slice.contains(v.procedure.pointed[:], entity) {
		add_local_block(v, entity, name, type, value)
	} else {
		append(&v.locals, Local{entity = entity, name = name, type = type, value = value, pointer = OPAQUE})
	}
}

// The new block lives until the end of the block of code, like a variable.
add_local_block :: proc(v: ^Verifier, entity: int, name, type: string, value: Value) -> (pointer: Term) {
	pointer = make_symbol(v.solver, .Int)
	append(&v.locals, Local{entity = entity, name = name, type = type, value = {term = OPAQUE}, pointer = pointer})
	add_block(v, {kind = .Block, pos = v.pos, pointer = pointer, allocator = v.stack, type = type, value = value})
	return
}

// Returns a pointer to the global variable. It's `Shared` and its contents aren't tracked, because any procedure can
// change them.
find_global :: proc(v: ^Verifier, entity: int) -> Term {
	for global in v.globals {
		if global.entity == entity {
			return global.pointer
		}
	}
	pointer := make_symbol(v.solver, .Int)
	append(&v.globals, Global{entity, pointer})
	assume(v, make_not(v.solver, is_null(v, pointer)))
	append(&v.shared, Chunk{kind = .Shared, pos = v.pos, pointer = pointer, allocator = v.forever})
	return pointer
}

// Returns an index to `chunks`, -1 when the variable isn't in memory or it isn't owned.
find_variable :: proc(v: ^Verifier, local: ^Local, is_whole := true) -> int {
	if local.pointer == OPAQUE || local.is_reference || local.has_ended {
		return -1
	}
	for chunk, i in v.chunks {
		if chunk.kind == .Block && chunk.pointer == local.pointer {
			return join_fields(v, i) if is_whole else i
		}
	}
	for chunk, i in v.chunks {
		is_variable := chunk.kind == .Block && chunk.allocator == v.stack
		if is_variable && proves(v, make_equal(v.solver, chunk.pointer, local.pointer)) {
			return join_fields(v, i) if is_whole else i
		}
	}
	return find_block(v, local.pointer, local.type, can_split = false, is_whole = is_whole)
}

// Ends lifetimes of variables from the index. They must be owned, otherwise something could still use their memory.
end_locals :: proc(v: ^Verifier, first: int) -> (ok: bool) {
	for i := len(v.locals) - 1; i >= first; i -= 1 {
		local := &v.locals[i]
		if local.pointer == OPAQUE || local.is_reference || local.has_ended {
			continue
		}
		v.unfoldings = 0
		index := find_variable(v, local)
		if index < 0 {
			fail(v, v.pos, "`%s` ends here, but `%s` isn't proved%s", local.name,
			     describe_chunk(v, {kind = .Block, pointer = local.pointer, allocator = v.stack}),
			     explain_missing(v, .Block, local.pointer))
			return
		}
		lose_chunk(v, index, fmt.aprintf("`%s` ended", local.name))
		local.has_ended = true
	}
	return true
}

add_checkpoint :: proc(v: ^Verifier, expr: ^ast.Expr, can_pass: bool) {
	for &checkpoint in v.checkpoints {
		if checkpoint.expr == expr {
			checkpoint.can_pass ||= can_pass
			return
		}
	}
	append(&v.checkpoints, Checkpoint{expr, can_pass})
}

expr_text :: proc(v: ^Verifier, expr: ^ast.Expr) -> string {
	return source_text(v.p, v.procedure.file, expr.pos.offset, expr.end.offset)
}

field_index :: proc(p: ^Program, struct_type, name: string) -> int {
	for field, i in struct_fields(p, struct_type) {
		if field.name == name {
			return i
		}
	}
	unreachable()
}

// Assigning can change the address or the representation, when the types differ.
convert :: proc(v: ^Verifier, value: Value, from, to: string) -> Value {
	if from == to || is_same_type(v.p, from, to) {
		return value
	}
	_, from_kind := resolve_type(v.p, from)
	_, to_kind := resolve_type(v.p, to)
	if value.term != OPAQUE {
		if strings.has_prefix(from, "untyped ") {
			#partial switch to_kind {
			case .Pointer, .Boolean, .Number, .Enum:
				return value
			case .Slice, .Dynamic: // from `nil`
				return make_value(v, to, is_zero = true)
			}
		}
		if from_kind == .Pointer && to == "rawptr" {
			return value
		}
	}
	if from_kind == .String && to_kind == .String {
		return value
	}
	if from_kind != .Array && to_kind == .Array { // all elements get the value
		element := element_type(v.p, to)
		return add_element(v, make_value(v, to, is_zero = true), element, convert(v, value, from, element))
	}
	return make_value(v, to)
}

// Finds memory for an access. The path ends when the pointer is `nil`. Contents of shared memory aren't tracked, so the
// result is then a new `Shared` chunk without a value. `fields` lead from an owned block to the place. The block can be
// larger than `place.type`, or smaller when some fields were taken out. With `is_address` only the address of the place is
// needed.
access :: proc(
	v: ^Verifier, place: Place, is_address := false,
) -> (block: ^Chunk, fields: []Place_Field, ok: bool) {
	pointer, type, expr := place.pointer, place.type, place.expr
	fields = place.fields
	null := is_null(v, pointer)
	not_null := make_not(v.solver, null)
	if !is_elements(type) { // otherwise the index was checked
		if v.p.check_nil && !proves(v, not_null) {
			if find_shared(v, pointer) < 0 {
				find_block(v, pointer, type, is_whole = false) // unfolding a predicate can prove it
			}
			if !proves(v, not_null) {
				fail(v, expr.pos, "`%s` may access memory through `nil`", expr_text(v, expr))
			}
			if v.stopped {
				return
			}
		}
		is_null := proves(v, null)
		if is_null && proves(v, FALSE) {
			return // the path can't happen
		}
		add_checkpoint(v, expr, !is_null)
		if is_null {
			return
		}
	}
	if !is_elements(type) || has_size(v.p, type) {
		assume(v, not_null)
	}
	shared := find_shared(v, pointer)
	index := -1
	is_missing := false // some elements were taken out and lost
	is_taken := false // the element is in its own block, it doesn't have to be returned to the array
	for chunk in v.chunks {
		is_taken ||= chunk.kind == .Block && chunk.is_field && chunk.pointer == pointer && is_same_type(v.p, chunk.type, type)
	}
	if !is_taken && (shared < 0 || find_loan(v, v.shared[shared].allocator) >= 0) {
		if array_index, steps, offset := find_owned_array(v, pointer, type); array_index >= 0 {
			fields = slice.concatenate([][]Place_Field{steps, fields})
			if len(steps) == 0 && len(fields) > 0 && fields[0].index < 0 {
				fields[0].at = add_offset(v, fields[0].at, offset)
			}
			if !is_address {
				array_index = join_used_parts(v, array_index, fields, OPAQUE, OPAQUE)
			}
			if array_index >= 0 {
				return &v.chunks[array_index], fields, true
			}
			is_missing, shared = true, -1
		}
	}
	if shared < 0 && !is_missing {
		index = find_block(v, pointer, type, is_whole = false)
		if index < 0 {
			shared = find_shared(v, pointer) // a predicate could have been unfolded
		}
	} else if shared >= 0 && find_loan(v, v.shared[shared].allocator) >= 0 {
		// More is known about owned memory.
		index = find_block(v, pointer, type, can_split = false, is_whole = false)
	}
	if index >= 0 {
		if is_address {
			return &v.chunks[index], fields, true
		}
		for index >= 0 && len(fields) > 0 && slice.contains(v.chunks[index].split, fields[0].index) {
			pointer = make_field(v.solver, pointer, fields[0].index)
			index = find_block(v, pointer, fields[0].type, can_split = false, is_whole = false)
			fields = fields[1:]
		}
		if index >= 0 && len(fields) == 0 {
			index = join_fields(v, index)
		} else if index >= 0 {
			index = join_used_parts(v, index, fields, OPAQUE, OPAQUE)
		}
		if index >= 0 {
			return &v.chunks[index], fields, true
		}
	}
	if shared < 0 || index < 0 && pointer != place.pointer {
		what := "elements of `%s` aren't" if place.is_iterated else "`%s` isn't"
		fail(v, expr.pos, "%s proved to be in live memory%s", fmt.aprintf(what, expr_text(v, expr)),
		     explain_missing(v, .Block, pointer))
		return
	}
	return new_clone(v.shared[shared]), fields, true
}

is_in_memory :: proc(v: ^Verifier, place: ^ast.Expr) -> bool {
	#partial switch e in place.derived_expr {
	case ^ast.Paren_Expr:
		return is_in_memory(v, e.expr)
	case ^ast.Deref_Expr:
		return true
	case ^ast.Index_Expr:
		_, kind := resolve_type(v.p, v.procedure.types[e.expr])
		return kind != .Array || is_in_memory(v, e.expr)
	case ^ast.Selector_Expr:
		return e.expr in v.procedure.types && (pointed_type(v.p, v.procedure.types[e.expr]) != "" || is_in_memory(v, e.expr))
	case ^ast.Ident:
		entity := find_entity(v.p, v.procedure.file, e.pos.offset)
		kind := v.p.semantics.entities[entity].kind
		return entity in v.p.globals || (kind == .Parameter || kind == .Variable) && find_local(v, entity).pointer != OPAQUE
	}
	return false
}

eval :: proc(v: ^Verifier, expr: ^ast.Expr) -> (value: Value, ok: bool) {
	s := v.solver
	type := v.procedure.types[expr]
	if is_in_memory(v, expr) {
		return read_place(v, eval_place(v, expr) or_return, type)
	}
	#partial switch e in expr.derived_expr {
	case ^ast.Paren_Expr:
		return eval(v, e.expr)

	case ^ast.Ident:
		entity := find_entity(v.p, v.procedure.file, e.pos.offset)
		if kind := v.p.semantics.entities[entity].kind; kind == .Parameter || kind == .Variable {
			return find_local(v, entity).value, true
		}
		return constant_value(v, entity, type), true

	case ^ast.Basic_Lit:
		if e.tok.kind == .Integer {
			if number, is_parsed := strconv.parse_i128(e.tok.text); is_parsed {
				return {term = make_integer(s, number)}, true
			}
		}
		if e.tok.kind == .String {
			return static_string(v, e.tok.text), true
		}
		return make_value(v, type), true

	case ^ast.Implicit_Selector_Expr:
		return constant_value(v, find_entity(v.p, v.procedure.file, e.field.pos.offset), type), true

	case ^ast.Selector_Expr:
		if param := context_param(e); param >= 0 {
			return v.contexts[param], true
		}
		if e.expr not_in v.procedure.types {
			return constant_value(v, find_entity(v.p, v.procedure.file, e.field.pos.offset), type), true
		}
		value = eval(v, e.expr) or_return
		value = field_value(v, value, v.procedure.types[e.expr], e.field.name)
		if value.term == OPAQUE && len(value.fields) == 0 {
			value = make_value(v, type)
		}
		return value, true

	case ^ast.Unary_Expr:
		if e.op.kind == .And {
			operand := ast.unparen_expr(e.expr)
			if _, is_literal := operand.derived_expr.(^ast.Comp_Lit); is_literal {
				value = eval(v, operand) or_return
				literal_type := v.procedure.types[operand]
				name := strings.concatenate({literal_type, "{...}"})
				return {term = add_local_block(v, -1 - operand.pos.offset, name, literal_type, value)}, true
			}
			pointer := address_of(v, eval_place(v, e.expr) or_return, expr_text(v, expr)) or_return
			return {term = pointer}, true
		}
		value = eval(v, e.expr) or_return
		if e.op.kind == .Not {
			return {term = make_not(s, value.term)}, true
		}
		if e.op.kind == .Sub && type == "untyped integer" && s.terms[value.term].kind == .Constant {
			return {term = make_integer(s, -s.terms[value.term].value)}, true
		}
		return make_value(v, type), true

	case ^ast.Binary_Expr:
		left := eval(v, e.left) or_return
		if e.op.kind == .Cmp_And || e.op.kind == .Cmp_Or {
			if decide(v, left.term) == (e.op.kind == .Cmp_Or) {
				return {term = TRUE if e.op.kind == .Cmp_Or else FALSE}, true
			}
			return eval(v, e.right)
		}
		right := eval(v, e.right) or_return
		#partial switch e.op.kind {
		case .Cmp_Eq, .Not_Eq, .Lt, .Gt, .Lt_Eq, .Gt_Eq:
			check_compared_strings(v, left, right, e.left, e.right) or_return
			return compare(v, e.op.kind, left, right, v.procedure.types[e.left], v.procedure.types[e.right]), true
		}
		return calculate(v, e.op.kind, left, right, type), true

	case ^ast.Comp_Lit:
		value = make_value(v, type, is_zero = true)
		contents: Value // of a dynamic array
		elements: [dynamic]Element // likewise
		_, kind := resolve_type(v.p, type)
		is_allocated := kind == .Dynamic && len(e.elems) > 0
		if is_allocated { // before elements are evaluated
			allocator := v.contexts[0].term // `context.allocator`
			check_allocator(v, e, allocator, "context.allocator", e.pos) or_return
			value = make_value(v, type)
			value.fields[3].term = allocator
			pointer, length, capacity := data_pointer(value), value.fields[1].term, value.fields[2].term
			memory := memory_type(v.p, type)
			contents = make_value(v, memory, is_zero = true)
			block := Chunk{kind = .Block, pos = e.pos, pointer = pointer, allocator = allocator, type = memory}
			block.value, block.length = contents, length
			add_block(v, block)
			zero := make_integer(s, 0)
			has_length := make_less(s, zero, length)
			if _, is_named := e.elems[0].derived_expr.(^ast.Field_Value); !is_named {
				has_length = make_equal(s, length, make_integer(s, i128(len(e.elems))))
			}
			has_memory := make_and(s, make_not(s, is_null(v, pointer)), has_length)
			has_memory = make_and(s, has_memory, make_not(s, make_less(s, capacity, length)))
			is_nil := make_and(s, is_null(v, pointer), make_and(s, make_equal(s, length, zero), make_equal(s, capacity, zero)))
			assume(v, make_or(s, has_memory, is_nil)) // the allocation can fail
		}
		for elem, i in e.elems { // evaluated in this order, even when they are named
			index, part_type, part_expr, _ := literal_part(v.p, v.procedure.file, type, elem, i)
			part := convert(v, eval(v, part_expr) or_return, v.procedure.types[part_expr], part_type)
			if is_allocated {
				contents = add_element(v, contents, part_type, part)
				if _, is_named := elem.derived_expr.(^ast.Field_Value); !is_named && tracks_elements(v, memory_type(v.p, type)) {
					append(&elements, Element{make_integer(s, i128(i)), part})
				}
			} else if index < 0 {
				_, is_named := elem.derived_expr.(^ast.Field_Value)
				at := OPAQUE if is_named else make_integer(s, i128(i))
				value = change_element(v, value, part_type, at, part, e.pos, "") or_return
			} else {
				value.fields[index] = part // `make_value` returned a new slice
			}
		}
		if is_allocated {
			index := find_block(v, data_pointer(value), memory_type(v.p, type))
			if index < 0 {
				fail(v, e.pos, "memory of `%s` is lost before its elements are stored there%s", expr_text(v, e),
				     explain_missing(v, .Block, data_pointer(value)))
				return
			}
			v.chunks[index].value, v.chunks[index].elements = contents, elements[:]
		}
		return value, true

	case ^ast.Index_Expr: // of an array which isn't in memory
		array := eval(v, e.expr) or_return
		length := array_length(array_type(v.p, v.procedure.types[e.expr]))
		index := check_index(v, e, make_integer(s, length)) or_return
		return read_fields(v, array, {{-1, type, index}}, type, expr.pos)

	case ^ast.Slice_Expr:
		source: Place
		zero := make_integer(s, 0)
		if array := array_type(v.p, v.procedure.types[e.expr]); array != "" {
			place: Place
			if pointed_type(v.p, v.procedure.types[e.expr]) != "" {
				place = {entity = -1, pointer = (eval(v, e.expr) or_return).term, type = array, expr = e.expr}
			} else {
				place = eval_place(v, e.expr) or_return
			}
			access(v, place, is_address = true) or_return // even `p[:]`, otherwise it could be `nil` and have elements
			base := address_of(v, place, fmt.aprintf("&%s", expr_text(v, e.expr))) or_return
			memory := memory_type(v.p, type)
			value = {term = OPAQUE, fields = make([]Value, 2)}
			value.fields[0].term = add_part(v, base, array, memory, fmt.aprintf("%s[:]", expr_text(v, e.expr)), zero,
			                                make_integer(s, array_length(array)))
			value.fields[1].term = make_integer(s, array_length(array))
			assume(v, make_not(s, is_null(v, value.fields[0].term)))
		} else {
			value, source = eval_sliced(v, e.expr) or_return
		}
		whole := value
		sliced_type := indexed_type(v.p, v.procedure.types[e.expr])
		if _, kind := resolve_type(v.p, sliced_type); kind == .Dynamic { // even `xs[:]` is only a part, it can't grow
			value = {term = OPAQUE, fields = make([]Value, 2)}
			base, base_type := data_pointer(whole), memory_type(v.p, sliced_type)
			name := fmt.aprintf("%s[:]", expr_text(v, e.expr))
			value.fields[0].term = add_part(v, base, base_type, memory_type(v.p, type), name, zero, whole.fields[1].term)
			value.fields[1] = whole.fields[1]
			assume(v, make_equal(s, is_null(v, value.fields[0].term), is_null(v, base)))
		}
		pointer, length := data_pointer(value), value.fields[1].term
		low, high := zero, length
		if e.low != nil {
			low = index_term(v, eval(v, e.low) or_return, v.procedure.types[e.low])
		}
		if e.high != nil {
			high = index_term(v, eval(v, e.high) or_return, v.procedure.types[e.high])
		}
		check_sliced(v, source, whole, {e.low, e.high}) or_return
		is_ordered := make_and(s, make_not(s, make_less(s, low, zero)), make_not(s, make_less(s, high, low)))
		check_bounds(v, expr, make_and(s, is_ordered, make_not(s, make_less(s, length, high)))) or_return
		if proves(v, make_equal(s, low, zero)) && proves(v, make_equal(s, high, length)) {
			return value, true
		}
		memory := memory_type(v.p, type)
		part := Value{term = OPAQUE, fields = make([]Value, 2)}
		part.fields[1].term = make_subtract(s, high, low)
		part.fields[0].term = add_part(v, pointer, memory, memory, expr_text(v, expr), low, part.fields[1].term)
		assume(v, make_equal(s, is_null(v, part.fields[0].term), is_null(v, pointer)))
		return part, true

	case ^ast.Call_Expr:
		if e not_in v.procedure.calls {
			entity, name := called_entity(v.p, v.procedure.file, e)
			if v.p.semantics.entities[entity].kind == .Type {
				return cast_value(v, eval(v, e.args[0]) or_return, v.procedure.types[e.args[0]], type), true
			}
			if name == "min" || name == "max" {
				return eval_min_max(v, e, name == "min")
			}
			if array := array_type(v.p, v.procedure.types[e.args[0]]); array != "" {
				return {term = make_integer(s, array_length(array))}, true // the compiler doesn't evaluate the argument
			}
			value, _ = eval_sliced(v, e.args[0]) or_return
			size := value.fields[2 if name == "cap" else 1]
			assume(v, make_not(s, make_less(s, size.term, make_integer(s, 0))))
			return size, true
		}
		results := eval_call(v, e) or_return
		return results[0] if len(results) > 0 else Value{term = OPAQUE}, true

	case ^ast.Or_Return_Expr, ^ast.Or_Branch_Expr:
		values := eval_values(v, expr) or_return
		return values[0] if len(values) > 0 else Value{term = OPAQUE}, true

	case ^ast.Ternary_If_Expr:
		selected := e.x if decide(v, (eval(v, e.cond) or_return).term) else e.y
		return convert(v, eval(v, selected) or_return, v.procedure.types[selected], type), true

	case ^ast.Type_Cast:
		return cast_value(v, eval(v, e.expr) or_return, v.procedure.types[e.expr], type), true

	case ^ast.Auto_Cast:
		return cast_value(v, eval(v, e.expr) or_return, v.procedure.types[e.expr], type), true
	}
	unreachable()
}

// Converts a number, a boolean or a value of an enumeration, or makes a string from bytes, which isn't a copy. Numbers are
// new symbols, unless they are surely the same.
cast_value :: proc(v: ^Verifier, value: Value, from, to: string) -> Value {
	_, from_kind := resolve_type(v.p, from)
	_, to_kind := resolve_type(v.p, to)
	if is_same_type(v.p, from, to) || from_kind == .Boolean && to_kind == .Boolean || to_kind == .String {
		return value
	}
	from_low, from_high, is_from_known := integer_range(v.p, from, word_bits = 64)
	to_low, to_high, is_to_known := integer_range(v.p, to, word_bits = 32)
	if info := v.solver.terms[value.term]; info.kind == .Constant && info.sort == .Int && !is_float(v.p, from) {
		from_low, from_high, is_from_known = info.value, info.value, true
	}
	if is_from_known && is_to_known && to_low <= from_low && from_high <= to_high {
		return value
	}
	return make_value(v, to)
}

// The result is exact when it surely fits in the type. Otherwise it's a symbol, the same one for the same operation.
calculate :: proc(v: ^Verifier, operator: tokenizer.Token_Kind, left, right: Value, type: string) -> Value {
	s := v.solver
	a, b := left.term, right.term
	definition, _ := resolve_type(v.p, type)
	low, high, is_known := integer_range(v.p, type, word_bits = 32)
	is_untyped := definition == "untyped integer"
	if !is_known && !is_untyped || a == OPAQUE || b == OPAQUE {
		return make_value(v, type)
	}
	is_sum := operator == .Add || operator == .Sub
	if is_untyped {
		LIMIT :: 1 << 100 // `i128` in the solver can't overflow
		for term in ([]Term{a, b}) {
			info := s.terms[term]
			is_sum &&= info.kind == .Constant && -LIMIT < info.value && info.value < LIMIT
		}
		if !is_sum {
			return make_value(v, type)
		}
		return {term = make_add(s, a, b) if operator == .Add else make_subtract(s, a, b)}
	}

	known: ^Operation
	for &operation in v.operations {
		if operation.operator == operator && operation.left == a && operation.right == b && operation.type == type {
			known = &operation
		}
	}
	is_exact := false
	exact: Term
	if is_sum && definition != "i128" {
		exact = make_add(s, a, b) if operator == .Add else make_subtract(s, a, b)
		if known != nil && known.result == exact {
			return {term = exact}
		}
		// Any value of the type is a limit, even when the size of the type depends on the target.
		is_above := make_not(s, make_less(s, exact, make_integer(s, low)))
		is_below := make_not(s, make_less(s, make_integer(s, high), exact))
		limits := slice.clone_to_dynamic([]Term{a, b})
		for integer in v.integers {
			if !slice.contains(limits[:], integer.term) && is_same_type(v.p, integer.type, type) {
				append(&limits, integer.term)
			}
		}
		for limit in limits {
			is_above = make_or(s, is_above, make_not(s, make_less(s, exact, limit)))
			is_below = make_or(s, is_below, make_not(s, make_less(s, limit, exact)))
		}
		is_traced := is_tracing(v) || v.are_queries_traced
		is_exact = proves(v, make_and(s, is_above, is_below),
		                  fmt.aprintf("%s fits in `%s`", describe_number(v, exact), type) if is_traced else "")
	}
	switch {
	case is_exact && known != nil:
		assume(v, make_equal(s, known.result, exact))
		known.result = exact
		return {term = exact}
	case known != nil:
		return {term = known.result}
	}
	result := Value{term = exact} if is_exact else make_value(v, type)
	append(&v.operations, Operation{operator, a, b, type, result.term})
	return result
}

eval_min_max :: proc(v: ^Verifier, expr: ^ast.Call_Expr, is_min: bool) -> (result: Value, ok: bool) {
	s := v.solver
	type := v.procedure.types[expr]
	if len(expr.args) == 1 { // of all values of the type
		low, high, is_known := integer_range(v.p, type, word_bits = 32)
		low_64, high_64, _ := integer_range(v.p, type, word_bits = 64)
		_, kind := resolve_type(v.p, type)
		if !is_known || kind == .Enum || low != low_64 && is_min || high != high_64 && !is_min {
			return make_value(v, type), true
		}
		return {term = make_integer(s, low if is_min else high)}, true
	}
	for arg, i in expr.args {
		value := eval(v, arg) or_return
		if i == 0 {
			result = value
			continue
		}
		is_better := make_less(s, value.term, result.term) if is_min else make_less(s, result.term, value.term)
		if is_better == TRUE || is_better == FALSE {
			result = value if is_better == TRUE else result
			continue
		}
		selected := make_symbol(s, .Int)
		for other in ([]Term{result.term, value.term}) {
			assume(v, make_not(s, make_less(s, other, selected) if is_min else make_less(s, selected, other)))
		}
		assume(v, make_or(s, make_equal(s, selected, result.term), make_equal(s, selected, value.term)))
		result.term = selected
	}
	return result, true
}

// Remembers that the new pointer is inside of the slice.
add_part :: proc(v: ^Verifier, base: Term, memory, type, text: string, offset, length: Term) -> Term {
	pointer := make_symbol(v.solver, .Int)
	append(&v.addresses, Field_Address{pointer, type, base, memory, -1, text, offset, length})
	return pointer
}

// The index as the program checks it. Larger types could be truncated before the check.
index_term :: proc(v: ^Verifier, value: Value, type: string) -> Term {
	definition, _ := resolve_type(v.p, type)
	if value.term == OPAQUE || definition == "i128" || definition == "u128" {
		return make_symbol(v.solver, .Int)
	}
	if low, high, is_known := integer_range(v.p, type, word_bits = 64); is_known && low == 0 {
		assume(v, make_not(v.solver, make_less(v.solver, value.term, make_integer(v.solver, 0))))
		assume(v, make_not(v.solver, make_less(v.solver, make_integer(v.solver, high), value.term)))
	}
	return value.term
}

// The path ends when the index is out of bounds, because the program does too. Without this check in the program it must be
// proved. Calls always check their conditions, `assert` too.
check_bounds :: proc(v: ^Verifier, expr: ^ast.Expr, is_inside: Term) -> (ok: bool) {
	if _, is_call := expr.derived_expr.(^ast.Call_Expr); v.unchecked && !is_call {
		trace(v, "check: `%s` is in bounds", expr_text(v, expr))
		if !proves(v, is_inside) {
			fail(v, expr.pos, "`%s` isn't proved to be in bounds, and because of `#no_bounds_check` the program doesn't check it",
			     expr_text(v, expr))
			return
		}
	}
	can_pass := !proves(v, make_not(v.solver, is_inside))
	if !can_pass && proves(v, FALSE) {
		return // the path can't happen
	}
	add_checkpoint(v, expr, can_pass)
	assume(v, is_inside)
	return can_pass
}

// `length` is of the slice or of the array.
check_index :: proc(v: ^Verifier, expr: ^ast.Index_Expr, length: Term) -> (index: Term, ok: bool) {
	index = index_term(v, eval(v, expr.index) or_return, v.procedure.types[expr.index])
	append(&v.integers, Integer{length, "int"})
	is_negative := make_less(v.solver, index, make_integer(v.solver, 0))
	ok = check_bounds(v, expr, make_and(v.solver, make_not(v.solver, is_negative), make_less(v.solver, index, length)))
	return
}

// Returns `xs` for `xs[:]`, `xs[0:]` and `string(xs)`, because the compiler doesn't copy the slice there.
uncopied_slice :: proc(v: ^Verifier, expr: ^ast.Expr) -> ^ast.Expr {
	whole := ast.unparen_expr(expr)
	for {
		converted: ^ast.Expr
		#partial switch e in whole.derived_expr {
		case ^ast.Call_Expr:
			if e not_in v.procedure.calls && len(e.args) == 1 {
				converted = e.args[0]
			}
		case ^ast.Type_Cast:
			converted = e.expr
		case ^ast.Auto_Cast:
			converted = e.expr
		}
		if converted != nil {
			if _, kind := resolve_type(v.p, v.procedure.types[whole]); kind != .String {
				break
			}
			whole = ast.unparen_expr(converted)
			continue
		}
		part := whole.derived_expr.(^ast.Slice_Expr) or_break
		if _, kind := resolve_type(v.p, v.procedure.types[part.expr]); kind != .Slice || part.high != nil {
			break
		}
		if part.low != nil {
			// It isn't known which expressions are constants, so just those which surely aren't zero are recognized.
			#partial switch low in ast.unparen_expr(part.low).derived_expr {
			case ^ast.Basic_Lit:
				if number, ok := strconv.parse_i128(low.tok.text); ok && number != 0 {
					return whole
				}
			case ^ast.Ident:
				entity := find_entity(v.p, v.procedure.file, low.pos.offset)
				if kind := v.p.semantics.entities[entity].kind; kind == .Parameter || kind == .Variable {
					return whole
				}
			}
		}
		whole = ast.unparen_expr(part.expr)
	}
	return whole
}

// Evaluates `xs` in `xs[i]`, `xs[i:j]` or `len(xs)`, it can also be a pointer to a slice, a dynamic array or a string. `source`
// is where it was read from, its `expr` is nil when it can't change.
eval_sliced :: proc(v: ^Verifier, expr: ^ast.Expr) -> (value: Value, source: Place, ok: bool) {
	operand := uncopied_slice(v, expr)
	type := v.procedure.types[operand]
	if pointed := pointed_type(v.p, type); pointed != "" {
		pointer := eval(v, operand) or_return
		source = {entity = -1, pointer = pointer.term, type = pointed, expr = operand}
		type = pointed
	} else if is_in_memory(v, operand) || is_dynamic_variable(v, operand) {
		source = eval_place(v, operand) or_return
	} else {
		return eval(v, operand) or_return, {}, true
	}
	return read_place(v, source, type) or_return, source, true
}

// Whether it's a dynamic array in a variable which isn't in memory. Calls like `append(&xs, x)` still change it.
is_dynamic_variable :: proc(v: ^Verifier, expr: ^ast.Expr) -> bool {
	_, kind := resolve_type(v.p, v.procedure.types[expr])
	return kind == .Dynamic && root_entity(v, expr) >= 0
}

// After indices are evaluated, the compiler can read the length or the pointer again. They must be the same as in `value`.
check_sliced :: proc(v: ^Verifier, source: Place, value: Value, indices: []^ast.Expr) -> (ok: bool) {
	Finder :: struct {
		v:         ^Verifier,
		has_calls: bool,
	}
	finder := Finder{v = v}
	visitor := ast.Visitor {
		visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			finder := (^Finder)(visitor.data)
			if call, is_call := node.derived.(^ast.Call_Expr); is_call {
				finder.has_calls ||= call in finder.v.procedure.calls
			}
			return visitor
		},
		data = &finder,
	}
	for index in indices {
		if index != nil {
			ast.walk(&visitor, index)
		}
	}
	if source.expr == nil || !finder.has_calls {
		return true
	}
	type := v.procedure.types[source.expr]
	sliced := indexed_type(v.p, type)
	if root := root_entity(v, source.expr); sliced == type && root in v.p.globals && root not_in v.p.changed_globals {
		return true
	}
	if source.entity < 0 {
		block, _ := access(v, source) or_return
		if block.kind == .Shared && is_region(v, block.allocator) {
			return true // no pointers can be stored there
		}
	}
	if !proves_same(v, value, read_place(v, source, sliced) or_return) {
		fail(v, source.expr.pos,
		     "`%s` may be changed by the call in its index, evaluate the index before and store it in a variable",
		     expr_text(v, source.expr))
		return
	}
	return true
}

// Goes through `fields` from the value to its part with the given type.
read_fields :: proc(
	v: ^Verifier, value: Value, fields: []Place_Field, type: string, pos: tokenizer.Pos,
) -> (result: Value, ok: bool) {
	original, value := value, value
	for field, i in fields { // to the first array with tracked elements
		if field.index < 0 {
			if value.array != 0 && field.at != OPAQUE {
				element, _ := take_element(v, array_chunk(v, value) or_return, field.at, pos) or_return
				return read_fields(v, element, fields[i + 1:], type, pos)
			}
			break
		}
		if field.index >= len(value.fields) {
			break
		}
		value = value.fields[field.index]
	}
	values, is_element := inner_values(original, fields)
	if !is_element && (values[0].term != OPAQUE || len(values[0].fields) > 0) {
		return values[0], true
	}
	result = make_value(v, type) // the type of the field could be unknown
	share :: proc(v: ^Verifier, result: Value, values: []Value, type: string, pos: tokenizer.Pos) {
		if is_plain(v.p, type) {
			return
		}
		if _, kind := resolve_type(v.p, type); kind == .Struct {
			for field, i in struct_fields(v.p, type) {
				inner := make([]Value, len(values))
				for value, j in values {
					inner[j] = value.fields[i] if i < len(value.fields) else {term = OPAQUE}
				}
				if i < len(result.fields) {
					share(v, result.fields[i], inner, field.type, pos)
				}
			}
			return
		}
		if region, is_known := shared_region(v, values, type); is_known {
			add_shared(v, result, type, region, pos)
			return
		}
		for value in values { // for messages
			#reverse for lost in v.lost {
				if lost.kind == .Shared && lost.pointer == data_pointer(value) {
					copy := lost
					copy.pointer = data_pointer(result)
					append(&v.lost, copy)
					return
				}
			}
		}
	}
	if is_element {
		share(v, result, values, type, pos)
	}
	return result, true
}

read_place :: proc(v: ^Verifier, place: Place, type: string) -> (value: Value, ok: bool) {
	if place.entity >= 0 {
		return read_fields(v, find_local(v, place.entity).value, place.fields, type, place.expr.pos)
	}
	block, fields := access(v, place) or_return
	if block.kind == .Block {
		if len(fields) > 0 && fields[0].at != OPAQUE && tracks_elements(v, block.type) {
			element, _ := take_element(v, chunk_index(v, block.id), fields[0].at, place.expr.pos) or_return
			return read_fields(v, element, fields[1:], type, place.expr.pos)
		}
		return read_fields(v, block.value, fields, type, place.expr.pos)
	}
	value = make_value(v, type)
	add_shared(v, value, type, block.allocator, place.expr.pos)
	return value, true
}

// `text` describes it when it's an address of an element. The place must be in memory.
address_of :: proc(v: ^Verifier, place: Place, text: string) -> (pointer: Term, ok: bool) {
	pointer = place.pointer
	if len(place.fields) == 0 {
		return pointer, true
	}
	access(v, place, is_address = true) or_return
	type := place.type
	for field in place.fields {
		base := pointer
		if field.index < 0 {
			pointer = add_part(v, base, type, field.type, text, field.at, make_integer(v.solver, 1))
			assume(v, make_not(v.solver, is_null(v, pointer)))
		} else {
			pointer = make_field(v.solver, base, field.index)
			is_known := false
			for address in v.addresses {
				is_known ||= address.pointer == pointer
			}
			if !is_known {
				append(&v.addresses, Field_Address{pointer, field.type, base, type, field.index, "", OPAQUE, OPAQUE})
				assume(v, make_not(v.solver, is_null(v, pointer)))
			}
		}
		type = field.type
	}
	return pointer, true
}

// The array can have an element with this value.
add_element :: proc(v: ^Verifier, array: Value, type: string, element: Value) -> (changed: Value) {
	changed.term = ARRAY
	if array.array != 0 {
		changed.array = new_array(v, v.arrays[abs(array.array) - 1])
	}
	is_static :: proc(v: ^Verifier, value: Value, type: string) -> bool {
		_, kind := resolve_type(v.p, type)
		switch kind {
		case .Nil, .Boolean, .Number, .Enum, .Allocator:
			return true
		case .Pointer, .String, .Slice, .Dynamic:
			return data_pointer(value) == v.static || data_pointer(value) == make_integer(v.solver, 0)
		case .Array:
			for element in value.fields {
				is_static(v, element, element_type(v.p, type)) or_return
			}
			return value.term == ARRAY
		case .Struct:
			fields := struct_fields(v.p, type)
			if len(fields) != len(value.fields) {
				return false
			}
			for field, i in fields {
				is_static(v, value.fields[i], field.type) or_return
			}
			return len(fields) > 0
		case .Unknown:
		}
		return false
	}
	if is_static(v, element, type) {
		changed.fields = array.fields
		return
	}
	changed.fields = slice.concatenate([][]Value{array.fields, {element}})
	return
}

// Comparing strings reads their memory, unless one of them is empty. `left_expr` can be nil.
check_compared_strings :: proc(v: ^Verifier, left, right: Value, left_expr, right_expr: ^ast.Expr) -> (ok: bool) {
	_, kind := resolve_type(v.p, v.procedure.types[left_expr])
	if kind != .String || proves_no_memory(v, left) || proves_no_memory(v, right) {
		return true
	}
	return check_readable(v, left_expr, left) && check_readable(v, right_expr, right)
}

// Checks that all elements of a string or a slice are live. Unlike `access` it doesn't say that there are some.
check_readable :: proc(v: ^Verifier, expr: ^ast.Expr, value: Value) -> (ok: bool) {
	pointer := data_pointer(value)
	if proves_no_memory(v, value) || find_shared(v, pointer) >= 0 {
		return true
	}
	index, fields, offset := find_owned_array(v, pointer, memory_type(v.p, v.procedure.types[expr]))
	if index >= 0 {
		index = join_used_parts(v, index, fields, offset, add_offset(v, offset, value.fields[1].term))
	}
	if index < 0 && find_shared(v, pointer) < 0 { // a predicate could have been unfolded
		fail(v, expr.pos, "`%s` isn't proved to be in live memory%s", expr_text(v, expr),
		     explain_missing(v, .Block, pointer))
		return
	}
	return true
}

// The result is a new symbol when it isn't known.
compare :: proc(
	v: ^Verifier, operator: tokenizer.Token_Kind, left, right: Value, left_type, right_type: string,
) -> Value {
	s := v.solver
	negate_if :: proc(s: ^Solver, term: Term, condition: bool) -> Value {
		return {term = make_not(s, term) if condition else term}
	}

	is_equality := operator == .Cmp_Eq || operator == .Not_Eq
	for type in ([]string{left_type, right_type}) {
		_, kind := resolve_type(v.p, type)
		if is_float(v.p, type) {
			return make_value(v, "bool") // NaN isn't equal to itself
		}
		if (kind == .Slice || kind == .Dynamic) && is_equality { // the other side is `nil`
			assume_nil_is_empty(v, left, left_type)
			assume_nil_is_empty(v, right, right_type)
			return negate_if(s, make_equal(s, data_pointer(left), data_pointer(right)), operator == .Not_Eq)
		}
		if kind == .String {
			left_empty, right_empty := is_empty(v, left), is_empty(v, right)
			if is_equality && (left_empty == TRUE || right_empty == TRUE) {
				return negate_if(s, right_empty if left_empty == TRUE else left_empty, operator == .Not_Eq)
			}
			return make_value(v, "bool")
		}
	}
	is_array := left.term == ARRAY || right.term == ARRAY
	if is_array || left.term == OPAQUE || right.term == OPAQUE {
		return make_value(v, "bool")
	}
	append(&v.integers, Integer{left.term, left_type}, Integer{right.term, right_type})
	#partial switch operator {
	case .Cmp_Eq, .Not_Eq:
		return negate_if(s, make_equal(s, left.term, right.term), operator == .Not_Eq)
	case .Lt, .Gt_Eq:
		return negate_if(s, make_less(s, left.term, right.term), operator == .Gt_Eq)
	case .Gt, .Lt_Eq:
		return negate_if(s, make_less(s, right.term, left.term), operator == .Lt_Eq)
	}
	unreachable()
}

// `literal` is written as in the source code.
static_string :: proc(v: ^Verifier, literal: string) -> Value {
	if literal == `""` || literal == "``" {
		return make_value(v, "string", is_zero = true)
	}
	// All literals can have the same pointer, because programs can't compare them.
	value := make_value(v, "string")
	value.fields[0].term = v.static
	if literal != "" && literal[0] == '"' {
		assume(v, make_not(v.solver, is_empty(v, value)))
	}
	add_shared(v, value, "string", v.static, v.pos)
	return value
}

constant_value :: proc(v: ^Verifier, entity: int, type: string) -> Value {
	e := &v.p.semantics.entities[entity]
	_, kind := resolve_type(v.p, type)
	#partial switch kind {
	case .Nil:
		return {term = make_integer(v.solver, 0)}
	case .Boolean:
		if e.value == "true" || e.value == "false" {
			return {term = TRUE if e.value == "true" else FALSE}
		}
	case .Number, .Enum:
		if number, ok := strconv.parse_i128(e.value); ok {
			return {term = make_integer(v.solver, number)}
		}
	case .String:
		return static_string(v, e.value)
	case .Array:
		if _, element_kind := resolve_type(v.p, element_type(v.p, type)); element_kind == .String {
			return make_value(v, type, is_zero = true) // it means that all elements are static
		}
	}
	return make_value(v, type)
}

// The value of `$N`. Types have none.
constant_param :: proc(v: ^Verifier, param: Variable) -> Value {
	return constant_value(v, param.entity, param.type) if param.type != "typeid" else {term = OPAQUE}
}

// `variable` must have a supported default value. It's evaluated by the caller, for a result by the procedure itself.
default_value :: proc(v: ^Verifier, file: ^ast.File, variable: Variable) -> Value {
	kind, entity := default_kind(v.p, file, variable)
	#partial switch kind {
	case .Zero:
		return make_value(v, variable.type, is_zero = true)
	case .Static:
		if _, type_kind := resolve_type(v.p, variable.type); type_kind == .String {
			return static_string(v, "")
		}
	case .Literal:
		token := ast.unparen_expr(variable.default).derived_expr.(^ast.Basic_Lit).tok
		if number, ok := strconv.parse_i128(token.text); ok && token.kind == .Integer {
			return convert(v, {term = make_integer(v.solver, number)}, "untyped integer", variable.type)
		}
		if token.kind == .String {
			return convert(v, static_string(v, token.text), "untyped string", variable.type)
		}
	case .Constant:
		type := v.p.semantics.types[v.p.semantics.entities[entity].type]
		return convert(v, constant_value(v, entity, type), type, variable.type)
	case .Context:
		return v.contexts[context_param(variable.default)]
	}
	return make_value(v, variable.type)
}

// Returns all values of the expression, a call can have several of them or none. When `or_return` or a similar expression
// leaves the statement, it sets `v.jump` and returns false.
eval_values :: proc(v: ^Verifier, expr: ^ast.Expr) -> (values: []Value, ok: bool) {
	operand: ^ast.Expr
	flow: Flow
	name := ""
	#partial switch e in ast.unparen_expr(expr).derived_expr {
	case ^ast.Call_Expr:
		if e in v.procedure.calls {
			return eval_call(v, e)
		}
	case ^ast.Or_Return_Expr:
		operand, flow.kind, name = e.expr, .Return, e.token.text
	case ^ast.Or_Branch_Expr:
		operand, flow.kind, name = e.expr, .Break if e.token.kind == .Or_Break else .Continue, e.token.text
		if e.label != nil {
			flow.label = e.label.derived_expr.(^ast.Ident).name
		}
	}
	if operand == nil {
		return slice.clone([]Value{eval(v, expr) or_return}), true
	}

	values = eval_values(v, operand) or_return
	types := value_types(v.procedure, operand)
	last := len(values) - 1
	_, kind := resolve_type(v.p, types[last])
	if decide(v, values[last].term if kind == .Boolean else is_null(v, values[last].term)) {
		return values[:last], true
	}
	trace(v, "`%s` leaves the statement", name)
	v.pos = expr.pos
	if flow.kind == .Return {
		index := len(v.procedure.results) - 1
		value := convert(v, values[last], types[last], v.procedure.results[index].type)
		store_result(v, index, value)
		flow.results = named_results(v)
		flow.results[index] = value
	}
	v.jump = flow
	return nil, false
}

// Results of calls are spread when there are fewer expressions than expected values.
eval_list :: proc(v: ^Verifier, exprs: []^ast.Expr, expected: int) -> (values: []Value, types: []string, ok: bool) {
	value_list: [dynamic]Value
	type_list: [dynamic]string
	for expr in exprs {
		if len(exprs) == expected {
			append(&value_list, eval(v, expr) or_return)
			append(&type_list, v.procedure.types[expr])
			continue
		}
		append(&value_list, ..(eval_values(v, expr) or_return))
		append(&type_list, ..value_types(v.procedure, expr))
	}
	return value_list[:], type_list[:], true
}

// Checks that the call or the literal can allocate from the allocator. `text` is its name.
check_allocator :: proc(
	v: ^Verifier, expr: ^ast.Expr, allocator: Term, text: string, pos: tokenizer.Pos,
) -> (ok: bool) {
	if is_usable(v, allocator) || find_arena(v, allocator) >= 0 {
		return true
	}
	for own_param, i in v.procedure.params {
		if !can_be_arena(v.procedure, i) || !proves(v, make_equal(v.solver, v.params[i].term, allocator)) {
			continue
		}
		if len(v.missing) > 0 {
			fail(v, expr.pos, "`%s` uses `%s`, which may be the same arena as `%s`, unless a contract of `%s` mentions `%s`",
			     expr_text(v, expr), text, describe_term(v, v.missing[0]), v.procedure.name, own_param.name)
			return
		}
		return true
	}
	is_known := false
	for lost in v.lost {
		is_known ||= lost.kind == .Arena && proves(v, make_equal(v.solver, lost.allocator, allocator))
	}
	for _, i in v.procedure.params {
		is_known ||= v.params[i].term == allocator && requires_arena(v.procedure, i)
	}
	if is_known {
		arena := describe_chunk(v, {kind = .Arena, allocator = allocator})
		fail(v, expr.pos, "`%s` uses `%s`, but `%s` isn't owned here%s", expr_text(v, expr), text, arena,
		     explain_missing(v, .Arena, allocator))
		return
	}
	stop_unsupported(v, pos, "allocator `%s`, which isn't a parameter,", text)
	return
}

eval_call :: proc(v: ^Verifier, expr: ^ast.Call_Expr) -> (results: []Value, ok: bool) {
	call := v.procedure.calls[expr]
	callee := call.callee
	if callee.builtin in ARRAY_BUILTINS {
		return eval_array_call(v, expr, call)
	}
	args := make([]Value, len(callee.params))
	for param, i in callee.params {
		if is_context(param) {
			index, _ := slice.linear_search(CONTEXT_PARAMS, param.name)
			args[i] = v.contexts[index] if index < len(v.contexts) else make_value(v, param.type)
		} else if param.is_constant && callee.builtin == .None {
			args[i] = constant_param(v, param)
		} else if call.args[i] == nil {
			args[i] = default_value(v, callee.file, param)
		}
	}
	elements := make([][]Value, len(callee.params)) // of slice literals
	for value in call.values {
		index, _ := slice.linear_search(call.args, value)
		param_type := callee.params[index].type
		if callee.params[index].is_constant {
			continue
		}
		if literal := slice_literal(v.p, value, param_type); literal != nil {
			definition, _ := resolve_type(v.p, param_type)
			elements[index] = make([]Value, len(literal.elems))
			for elem, i in literal.elems {
				elements[index][i] = convert(v, eval(v, elem) or_return, v.procedure.types[elem], definition[2:])
			}
			args[index] = make_value(v, param_type, is_zero = len(literal.elems) == 0)
			if len(literal.elems) > 0 {
				args[index].fields[1].term = make_integer(v.solver, i128(len(literal.elems)))
			}
			continue
		}
		args[index] = eval(v, value) or_return
		if callee.builtin == .None {
			args[index] = convert(v, args[index], v.procedure.types[value], param_type)
		}
	}
	// The callee can use all allocators for which it doesn't require `arena`. With `is_before` it checks only those which can
	// be one of the arenas which the callee gets.
	check_allocators :: proc(
		v: ^Verifier, expr: ^ast.Call_Expr, call: Call, args: []Value, is_before := false,
	) -> (ok: bool) {
		for param, i in call.callee.params {
			if _, kind := resolve_type(v.p, param.type); kind != .Allocator || requires_arena(call.callee, i) ||
			   can_be_arena(call.callee, i) != is_before {
				continue
			}
			text := param.name
			arg := call.args[i]
			if !is_context(param) {
				text = expr_text(v, arg) if arg != nil else source_text(v.p, call.callee.file, param.default.pos.offset, param.default.end.offset)
			}
			check_allocator(v, expr, args[i].term, text, arg.pos if arg != nil else expr.pos) or_return
		}
		return true
	}
	results = make([]Value, len(callee.results))
	for result, i in callee.results {
		results[i] = make_value(v, result.type)
	}
	v.called, v.results = callee, results

	switch callee.builtin {
	case .New:
		check_allocators(v, expr, call, args) or_return
		type := pointed_type(v.p, v.procedure.types[expr])
		pointer := make_symbol(v.solver, .Int)
		results[0] = {term = pointer}
		if decide(v, is_null(v, pointer)) {
			// Without this assumption about allocators the program would have to check the pointer instead of the error.
			if has_size(v.p, type) {
				assume(v, make_not(v.solver, is_null(v, results[1].term)))
			}
		} else {
			results[1].term = make_integer(v.solver, 0)
			block := Chunk{kind = .Block, pos = expr.pos, pointer = pointer, allocator = args[1].term, type = type}
			block.value = make_value(v, type, is_zero = true)
			add_block(v, block)
		}

	case .Make:
		check_allocators(v, expr, call, args) or_return
		type := v.procedure.types[expr]
		length := index_term(v, args[1], v.procedure.types[call.args[1]])
		is_zero := make_equal(v.solver, length, make_integer(v.solver, 0))
		assume(v, make_not(v.solver, make_less(v.solver, length, make_integer(v.solver, 0)))) // otherwise it panics
		pointer := make_symbol(v.solver, .Int)
		assume(v, make_or(v.solver, make_not(v.solver, is_zero), is_null(v, pointer)))
		if decide(v, is_null(v, pointer)) {
			results[0] = make_value(v, type, is_zero = true)
			assume(v, make_or(v.solver, is_zero, make_not(v.solver, is_null(v, results[1].term))))
		} else {
			results[0] = Value{term = OPAQUE, fields = make([]Value, 2)}
			results[0].fields[0].term, results[0].fields[1].term = pointer, length
			results[1].term = make_integer(v.solver, 0)
			block := Chunk{kind = .Block, pos = expr.pos, pointer = pointer, allocator = args[2].term, length = length}
			block.type = memory_type(v.p, type)
			block.value = make_value(v, block.type, is_zero = true)
			if tracks_elements(v, block.type) {
				block.ranges = slice.clone([]Element_Range{{low = make_integer(v.solver, 0), high = length}})
			}
			add_block(v, block)
		}

	case .Make_Dynamic:
		check_allocators(v, expr, call, args) or_return
		s := v.solver
		zero := make_integer(s, 0)
		allocator, length := zero, zero
		capacity := OPAQUE
		for param, i in callee.params {
			switch param.name {
			case "len":
				length = index_term(v, args[i], v.procedure.types[call.args[i]])
			case "cap":
				capacity = index_term(v, args[i], v.procedure.types[call.args[i]])
			case "allocator":
				allocator = args[i].term
			}
		}
		if capacity == OPAQUE {
			capacity = length
		}
		// Otherwise it panics.
		assume(v, make_and(s, make_not(s, make_less(s, length, zero)), make_not(s, make_less(s, capacity, length))))
		if capacity == zero {
			results[0] = make_value(v, v.procedure.types[expr], is_zero = true)
			results[0].fields[3].term = allocator
			break
		}
		// The path isn't split, because it would be needed for each array.
		array := make_value(v, v.procedure.types[expr])
		array.fields[3].term = allocator
		results[0] = array
		block := Chunk{kind = .Block, pos = expr.pos, pointer = data_pointer(array), allocator = allocator}
		block.length = array.fields[1].term
		block.type = memory_type(v.p, v.procedure.types[expr])
		block.value = make_value(v, block.type, is_zero = true)
		if tracks_elements(v, block.type) {
			block.ranges = slice.clone([]Element_Range{{low = zero, high = array.fields[1].term}})
		}
		add_block(v, block)
		has_memory := make_not(s, is_null(v, block.pointer))
		has_memory = make_and(s, has_memory, make_not(s, make_equal(s, capacity, zero)))
		has_memory = make_and(s, has_memory, make_equal(s, array.fields[1].term, length))
		has_memory = make_and(s, has_memory, make_equal(s, array.fields[2].term, capacity))
		has_memory = make_and(s, has_memory, is_null(v, results[1].term)) // there is no error
		is_nil := make_and(s, is_null(v, block.pointer), is_empty(v, array))
		is_nil = make_and(s, is_nil, make_equal(s, array.fields[2].term, zero))
		is_nil = make_and(s, is_nil, make_or(s, make_equal(s, capacity, zero), make_not(s, is_null(v, results[1].term))))
		assume(v, make_or(s, has_memory, is_nil))

	case .Delete_Dynamic: // the allocator is a part of the value
		array := args[0]
		pointer := data_pointer(array)
		if proves(v, is_null(v, pointer)) {
			break
		}
		index := find_block(v, pointer, memory_type(v.p, v.procedure.types[call.args[0]]))
		if index < 0 {
			fail(v, expr.pos, "`%s` needs `owns %s`, which isn't proved%s", expr_text(v, expr), expr_text(v, call.args[0]),
			     explain_missing(v, .Block, pointer))
			return
		}
		lose_chunk(v, index, fmt.aprintf("`%s`", expr_text(v, expr)))

	case .Append, .Clear, .Pop, .Pop_Safe, .Remove, .Remove_Range, .Reserve, .Resize, .Append_Nothing, .Inject, .Assign, .Shrink:
		unreachable()

	case .Free, .Delete:
		check_allocators(v, expr, call, args) or_return
		pointer, allocator := data_pointer(args[0]), args[1].term
		if pointer == OPAQUE {
			stop_unsupported(v, expr.pos, "`%s`", expr_text(v, expr))
			return
		}
		if decide(v, is_null(v, pointer)) {
			break
		}
		wanted := describe_chunk(v, {kind = .Block, pointer = pointer, allocator = allocator})
		index := find_block(v, pointer, memory_type(v.p, v.procedure.types[call.args[0]]))
		if index < 0 {
			fail(v, expr.pos, "`%s` needs `%s`, which isn't proved%s", expr_text(v, expr), wanted,
			     explain_missing(v, .Block, pointer))
			return
		}
		if v.chunks[index].is_field || !proves(v, make_equal(v.solver, v.chunks[index].allocator, allocator)) {
			fail(v, expr.pos, "`%s` needs `%s`, but only `%s` is proved", expr_text(v, expr), wanted,
			     describe_chunk(v, v.chunks[index]))
			return
		}
		lose_chunk(v, index, fmt.aprintf("`%s`", expr_text(v, expr)))

	case .Copy:
		s := v.solver
		count := results[0].term
		assume(v, make_not(s, make_less(s, count, make_integer(s, 0))))
		is_same := FALSE // as one of the lengths
		for arg, i in args {
			length := arg.fields[1].term
			assume_nil_is_empty(v, arg, v.procedure.types[call.args[i]])
			assume(v, make_not(s, make_less(s, length, count)))
			is_same = make_or(s, is_same, make_equal(s, count, length))
		}
		assume(v, is_same)
		if decide(v, make_equal(s, count, make_integer(s, 0))) {
			break
		}
		element := element_type(v.p, v.procedure.types[call.args[0]])
		places: [2]Place // of any copied element
		for &place, i in places {
			place = {entity = -1, pointer = data_pointer(args[i]), expr = call.args[i], is_iterated = true}
			place.type = memory_type(v.p, v.procedure.types[call.args[i]])
			place.fields = slice.clone([]Place_Field{{-1, element, OPAQUE}})
		}
		store(v, places[0], read_place(v, places[1], element) or_return) or_return

	case .Free_All:
		text := fmt.aprintf("`%s`", expr_text(v, expr))
		index := find_owned_arena(v, args[0].term, expr.pos, text) or_return
		reset_arena(v, index, text)

	case .Temp_Guard:
		if !decide(v, args[0].term) { // `ignore`
			param, _ := slice.linear_search(CONTEXT_PARAMS, "context.temp_allocator")
			allocator := v.contexts[param].term
			find_owned_arena(v, allocator, expr.pos, fmt.aprintf("`%s`", expr_text(v, expr))) or_return
			v.guard = allocator
		}

	case .Assert:
		if expr_text(v, call.args[0]) == "false" {
			return // the program should never get here, so it isn't an error that it always fails
		}
		check_bounds(v, expr, args[0].term) or_return

	case .None:
		is_possible :: proc(v: ^Verifier, state: State) -> bool {
			if v.step == len(v.steps) {
				possibility := find_state(v, state)
				trace(v, "check: contracts don't contradict what is known: %v", possibility)
				append(&v.steps, Step{answer = possibility != .Impossible})
			}
			v.step += 1
			return v.steps[v.step - 1].answer
		}
		check_allocators(v, expr, call, args, is_before = true) or_return
		before := clone_state(v.state) if callee.proof.trusted else {}
		scope := Scope{params = args, callee = callee}
		v.pos = expr.pos
		// The compiler believes that nothing else leads to memory of `#no_alias` parameters. So the memory is taken away and
		// everything reachable from the arguments, including the memory itself, must still be live.
		for param, i in callee.params {
			arg := call.args[i]
			if !param.no_alias || arg != nil && slice_literal(v.p, arg, param.type) != nil { // nothing can lead to a literal
				continue
			}
			arg_pos := arg.pos if arg != nil else expr.pos
			pointer, type := data_pointer(args[i]), memory_type(v.p, param.type)
			if pointer == OPAQUE || type == "" {
				stop_unsupported(v, arg_pos, "`#no_alias %s` with type `%s`", param.name, param.type)
				return
			}
			_, kind := resolve_type(v.p, param.type)
			has_capacity := kind == .Dynamic // so there can be memory even when it's empty
			if decide(v, is_null(v, pointer) if has_capacity else is_empty(v, args[i])) {
				continue
			}
			trace(v, "check: only `#no_alias %s` of `%s` leads to its memory", param.name, callee.name)
			saved := clone_state(v.state)
			v.nesting += 1
			v.unfoldings = 0
			index := find_block(v, pointer, type, can_take = true)
			if index < 0 {
				fail(v, arg_pos, "`%s` has `#no_alias %s`, so memory of `%s` must be owned here, but that isn't proved%s", callee.name,
				     param.name, expr_text(v, arg) if arg != nil else param.name, explain_missing(v, .Block, pointer))
				return
			}
			// It's moved to an address which nothing else knows.
			moved, value := v.chunks[index], args[i]
			lose_chunk(v, index, fmt.aprintf("`#no_alias %s` of `%s`", param.name, callee.name))
			moved.pointer = make_symbol(v.solver, .Int)
			if len(value.fields) > 0 {
				value.fields = slice.clone(value.fields)
				value.fields[0].term = moved.pointer
			} else {
				value.term = moved.pointer
			}
			append(&v.chunks, moved)
			v.moved = moved.pointer

			visited := Live_Visited{loan = len(v.loans)}
			append(&v.loans, Loan{region = OPAQUE})
			purpose := fmt.aprintf("only `#no_alias %s` of `%s` can lead to its memory, everything else must lead to other live memory",
			                       param.name, callee.name)
			for other, j in callee.params {
				if j == i {
					check_live(v, &visited, value, param.type, arg_pos, purpose) or_return
					continue
				}
				if call.args[j] == nil {
					continue // default values contain only static data
				}
				if literal := slice_literal(v.p, call.args[j], other.type); literal != nil {
					definition, _ := resolve_type(v.p, other.type)
					for element, k in elements[j] {
						check_live(v, &visited, element, definition[2:], literal.elems[k].pos, purpose) or_return
					}
					continue
				}
				check_live(v, &visited, args[j], other.type, call.args[j].pos, purpose) or_return
			}
			step := v.step
			v.state = saved
			v.step = step
		}
		for contract in callee.proof.contracts {
			if contract.kind != .Ensures {
				v.unfoldings = 0
				scope.purpose = fmt.aprintf("`%s` requires `%s`", callee.name, assertion_text(contract.assertion))
				trace(v, "check: %s", scope.purpose)
				consume(v, &scope, contract.assertion) or_return
			}
		}
		check_allocators(v, expr, call, args) or_return
		invalidate(v, fmt.aprintf("`%s`", expr_text(v, expr)))
		places := live_places(v.p, callee)
		first_loan := len(v.loans)
		resize(&v.loans, first_loan + len(places))
		for &loan in v.loans[first_loan:] {
			loan.region = OPAQUE
		}
		for place, i in places {
			arg := call.args[place.param]
			visited := Live_Visited{loan = first_loan + i}
			purpose := fmt.aprintf("`%s` needs live memory in `%s` and everything reachable from it", callee.name,
			                       place.name)
			if place.assertion != nil {
				for argument in scope.live {
					if argument.assertion == place.assertion {
						trace(v, "check: %s", purpose)
						check_live(v, &visited, argument.value, place.type, expr.pos, purpose) or_return
					}
				}
				continue
			}
			if arg == nil {
				continue // default values contain only static data
			}
			trace(v, "check: %s", purpose)
			if literal := slice_literal(v.p, arg, callee.params[place.param].type); literal != nil {
				for contract in callee.proof.contracts {
					is_returned := contract.kind != .Requires && returns_from(v.p, contract.assertion, place)
					if len(literal.elems) > 0 && is_returned {
						stop_unsupported(v, arg.pos, "borrowing from slice literal `%s`", expr_text(v, arg)) // it's on the stack
						return
					}
				}
				definition, _ := resolve_type(v.p, place.type)
				for element, j in elements[place.param] {
					check_live(v, &visited, element, definition[2:], literal.elems[j].pos, purpose) or_return
				}
				continue
			}
			value := live_value(v, callee, args, place)
			check_live(v, &visited, value, place.type, arg.pos, purpose) or_return
		}
		scope = {params = args, results = results, old = new_clone(scope), callee = callee, loan = first_loan, kept = scope.kept}
		scope.keeps_kept, scope.has_returned = true, callee.returns_memory
		for contract in callee.proof.contracts {
			if contract.kind != .Requires {
				trace(v, "assume: `%s` ensures `%s`", callee.name, assertion_text(contract.assertion))
				produce(v, &scope, contract.assertion) or_return
			}
		}
		for &chunk in v.chunks { // a later assertion could say which block it is
			if chunk.kind == .Block {
				restore_allocator(v, &chunk)
			}
		}
		for returned in scope.returned {
			path := returned.assertion.values[0]
			region := region_of(v, returned_reach(v, &scope, returned.assertion) or_return)
			add_shared(v, returned.value, path.types[len(path.steps)], region, v.pos)
		}
		remove_range(&v.loans, first_loan, first_loan + len(places))
		// If the procedure was verified, a contradiction would mean that it really doesn't return.
		if callee.proof.trusted {
			if !is_possible(v, v.state) {
				if is_possible(v, before) {
					add_checkpoint(v, expr, false)
				}
				return
			}
			add_checkpoint(v, expr, true)
		}
	}
	return results, true
}

// Returns `xs` for the argument `&xs`, which isn't an ordinary use of the address, or nil for other pointers.
changed_array :: proc(call: Call) -> ^ast.Expr {
	unary, is_unary := ast.unparen_expr(call.args[0]).derived_expr.(^ast.Unary_Expr)
	return ast.unparen_expr(unary.expr) if is_unary else nil
}

// Calls a procedure which changes the dynamic array in its first argument.
eval_array_call :: proc(v: ^Verifier, expr: ^ast.Call_Expr, call: Call) -> (results: []Value, ok: bool) {
	s := v.solver
	zero := make_integer(s, 0)
	builtin := call.callee.builtin
	text := expr_text(v, expr)
	type := pointed_type(v.p, v.procedure.types[call.args[0]])
	element_type := element_type(v.p, type)
	_, element_kind := resolve_type(v.p, element_type)
	memory := memory_type(v.p, type)

	place: Place // of the array
	operand := changed_array(call)
	if operand != nil {
		place = eval_place(v, operand) or_return
	} else {
		operand = call.args[0]
		place = {entity = -1, pointer = (eval(v, operand) or_return).term, type = type, expr = operand}
	}
	name := expr_text(v, place.expr)
	if operand == call.args[0] {
		name = fmt.aprintf("%s^", name)
	}
	values := make([]Value, len(call.args)) // the first one isn't used
	for arg, i in call.args[1:] {
		values[i + 1] = eval(v, arg) or_return
	}
	results = make([]Value, len(call.callee.results))
	for result, i in call.callee.results {
		results[i] = make_value(v, v.procedure.types[expr] if i == 0 else result.type)
	}
	v.called, v.results = call.callee, results

	is_index :: proc(builtin: Builtin, arg: int) -> bool {
		return arg == 1 && (builtin == .Inject || builtin == .Assign)
	}
	// Elements from the `arg` are added one by one, not the argument itself.
	is_spread :: proc(v: ^Verifier, expr: ^ast.Call_Expr, arg: ^ast.Expr, element_kind: Type_Kind) -> bool {
		_, kind := resolve_type(v.p, v.procedure.types[arg])
		return expr.ellipsis.kind == .Ellipsis || kind == .String && element_kind != .String
	}
	// Bounds are checked before `nil` in `inject_at`, `assign_at` returns when the index is negative or nothing is assigned.
	position, before_start := OPAQUE, FALSE
	if builtin == .Inject || builtin == .Assign {
		position = index_term(v, values[1], v.procedure.types[call.args[1]])
		before_start = make_less(s, position, zero)
	}
	if builtin == .Inject {
		check_bounds(v, expr, make_not(s, before_start)) or_return
	}
	if operand == call.args[0] {
		reads_nil := TRUE // `nil` is an error
		#partial switch builtin {
		case .Assign:
			reads_nil = make_not(s, before_start)
			for arg, i in call.args[2:] {
				if is_spread(v, expr, arg, element_kind) {
					reads_nil = make_and(s, reads_nil, make_not(s, is_empty(v, values[i + 2])))
				}
			}
		case .Append, .Append_Nothing, .Clear, .Inject, .Reserve, .Resize, .Shrink:
			reads_nil = FALSE
		}
		if reads_nil != TRUE && decide(v, is_null(v, place.pointer)) && !decide(v, reads_nil) { // it does nothing
			for result, i in call.callee.results {
				is_known := builtin != .Assign || i > 0
				results[i] = make_value(v, v.procedure.types[expr] if i == 0 else result.type, is_zero = is_known)
			}
			return results, true
		}
	}
	array := read_place(v, place, type) or_return
	pointer, length := data_pointer(array), array.fields[1].term
	assume_nil_is_empty(v, array, type)
	assume(v, make_not(s, make_less(s, length, zero)))
	changed := Value{term = OPAQUE, fields = slice.clone(array.fields)}

	#partial switch builtin {
	case .Clear:
		append(&v.shortened, pointer)
		changed.fields[1].term = zero
		store(v, place, changed) or_return
		return results, true
	case .Pop, .Pop_Safe, .Remove, .Remove_Range:
		#partial switch builtin {
		case .Pop:
			check_bounds(v, expr, make_less(s, zero, length)) or_return
		case .Pop_Safe:
			if decide(v, make_equal(s, length, zero)) {
				results[0], results[1].term = make_value(v, element_type, is_zero = true), FALSE
				return results, true
			}
			results[1].term = TRUE
		case .Remove:
			removed := index_term(v, values[1], v.procedure.types[call.args[1]])
			check_bounds(v, expr, make_and(s, make_not(s, make_less(s, removed, zero)), make_less(s, removed, length))) or_return
		case .Remove_Range:
			low := index_term(v, values[1], v.procedure.types[call.args[1]])
			high := index_term(v, values[2], v.procedure.types[call.args[2]])
			is_ordered := make_and(s, make_not(s, make_less(s, low, zero)), make_not(s, make_less(s, high, low)))
			check_bounds(v, expr, make_and(s, is_ordered, make_not(s, make_less(s, length, high)))) or_return
			if decide(v, make_equal(s, low, high)) {
				return results, true
			}
		}
		// The element which is removed, or the first one of them.
		last := make_add(s, length, make_integer(s, -1))
		low, high := last, length
		#partial switch builtin {
		case .Pop, .Pop_Safe:
			if strings.has_prefix(call.callee.name, "pop_front") {
				low, high = zero, make_integer(s, 1)
			}
		case .Remove:
			low = index_term(v, values[1], v.procedure.types[call.args[1]])
			high = make_add(s, low, make_integer(s, 1))
		case .Remove_Range:
			low = index_term(v, values[1], v.procedure.types[call.args[1]])
			high = index_term(v, values[2], v.procedure.types[call.args[2]])
		}
		any_element := Place{entity = -1, pointer = pointer, type = memory, expr = place.expr, is_iterated = true}
		any_element.fields = slice.clone([]Place_Field{{-1, element_type, low}})
		element := read_place(v, any_element, element_type) or_return
		if builtin == .Pop || builtin == .Pop_Safe {
			results[0] = element
		}
		is_last := builtin == .Pop || builtin == .Pop_Safe
		is_last &&= !strings.has_prefix(call.callee.name, "pop_front")
		if !is_last || tracks_elements(v, memory) {
			if !is_last { // others move too
				any_element.fields[0].at = OPAQUE
			}
			block, _ := access(v, any_element) or_return
			if block.kind == .Shared {
				if !is_last {
					store(v, any_element, element) or_return
				}
			} else {
				if tracks_elements(v, memory) {
					array_index := chunk_index(v, block.id)
					if strings.has_prefix(call.callee.name, "unordered") {
						value, _ := take_element(v, array_index, last, expr.pos) or_return
						_, i := take_element(v, array_index, low, expr.pos) or_return
						v.chunks[array_index].elements = slice.clone(v.chunks[array_index].elements)
						v.chunks[array_index].elements[i].value = value
						low, high = last, length
					}
					replace_elements(v, array_index, low, high, low)
					block = &v.chunks[array_index]
				}
				// Other elements move inside of the block, so everything known about all elements stays true. The last one could
				// be removed too, but it isn't distinguished.
				if !is_last && !is_plain(v.p, element_type) {
					end_loans(v, block^, fmt.aprintf("`%s` moved elements", text))
				}
			}
		}
		append(&v.shortened, pointer)
		changed.fields[1].term = make_subtract(s, length, make_subtract(s, high, low))
		store(v, place, changed) or_return
		return results, true
	}

	// The array grows or shrinks. It isn't known whether the memory moves, so everything which refers to the old one is lost.
	new_elements: [dynamic]Value
	is_longer := builtin == .Append_Nothing // surely, unless the allocation fails
	adds_elements := builtin == .Append || builtin == .Inject || builtin == .Assign
	for arg, i in call.args[1:] if adds_elements else nil {
		if is_index(builtin, i + 1) {
			continue
		}
		value, arg_type := values[i + 1], v.procedure.types[arg]
		if !is_spread(v, expr, arg, element_kind) {
			append(&new_elements, convert(v, value, arg_type, element_type))
			is_longer = true
			continue
		}
		// All elements of a slice or a string are appended.
		if is_plain(v.p, element_type) {
			check_readable(v, arg, value) or_return
		} else if !decide(v, is_empty(v, value)) {
			source := Place{entity = -1, pointer = data_pointer(value), expr = arg, is_iterated = true}
			source.type = memory_type(v.p, arg_type)
			source.fields = slice.clone([]Place_Field{{-1, element_type, OPAQUE}})
			append(&new_elements, read_place(v, source, element_type) or_return)
		}
	}
	is_nil := is_null(v, pointer)
	is_missing := misses_allocator(v, array)
	index := -1 if proves(v, is_nil) else find_block(v, pointer, memory)
	if index < 0 && !proves(v, is_nil) {
		reason := explain_missing(v, .Block, pointer)
		if shared := find_shared(v, pointer); shared >= 0 {
			reason = fmt.aprintf("\n\tonly `%s` is, and such arrays can't %s", describe_chunk(v, v.shared[shared]),
			                     "shrink" if builtin == .Shrink else "grow")
		}
		fail(v, expr.pos, "`%s` needs `owns %s`, which isn't proved%s", text, name, reason)
		return
	}
	block := Chunk{kind = .Block, pointer = pointer, type = memory, allocator = array_allocator(v, array)}
	block.value = make_value(v, memory, is_zero = true)
	if index >= 0 {
		block = v.chunks[index]
	}
	if !proves(v, make_not(s, is_missing)) {
		current := v.contexts[0].term // `context.allocator`
		check_allocator(v, expr, current, "context.allocator", expr.pos) or_return
		if index >= 0 && !block.is_unnamed && !proves(v, uses_allocator(v, array, block.allocator, current)) {
			fail(v, expr.pos,
			     "`%s` would allocate from the new `context.allocator` if `%s` has no allocator yet, but it was `%s`", text,
			     name, describe_chunk(v, block))
			return
		}
		if proves(v, is_missing) {
			block.allocator = current
		} else if index < 0 || block.is_unnamed {
			block.allocator = make_symbol(s, .Int)
			uses_own := make_and(s, make_not(s, is_missing), make_equal(s, block.allocator, array_allocator(v, array)))
			uses_current := make_and(s, is_missing, make_equal(s, block.allocator, current))
			assume(v, make_or(s, uses_own, uses_current))
		}
	} else if index < 0 {
		check_allocator(v, expr, block.allocator, describe_term(v, block.allocator), expr.pos) or_return
	}

	new_pointer, new_length, new_capacity := make_symbol(s, .Int), make_symbol(s, .Int), make_symbol(s, .Int)
	has_error := make_not(s, is_null(v, results[len(results) - 1].term))
	stays_nil := is_null(v, new_pointer)
	if builtin == .Shrink { // it can lose the whole block
		assume(v, make_or(s, make_not(s, is_nil), stays_nil))
		assume(v, make_not(s, make_less(s, array.fields[2].term, new_capacity)))
	} else {
		assume(v, make_or(s, is_nil, make_not(s, stays_nil)))
		assume(v, make_not(s, make_less(s, new_capacity, array.fields[2].term)))
	}
	assume(v, make_not(s, make_less(s, new_length, zero)))
	assume(v, make_not(s, make_less(s, array.fields[2].term, length)))
	changed.fields[0].term, changed.fields[1].term, changed.fields[2].term = new_pointer, new_length, new_capacity
	is_enough := TRUE // it may not have been necessary to allocate
	#partial switch builtin {
	case .Append, .Append_Nothing:
		assume(v, make_equal(s, new_length, make_add(s, length, results[0].term))) // some of them can be added even with an error
		assume(v, make_not(s, make_less(s, results[0].term, zero)))
		if is_longer {
			count := i128(max(len(call.args) - 1, 1))
			assume(v, make_not(s, make_less(s, make_integer(s, count), results[0].term)))
			assume(v, make_or(s, has_error, make_and(s, make_equal(s, results[0].term, make_integer(s, count)), make_not(s, stays_nil))))
		}
	case .Inject, .Assign:
		is_done := results[0].term
		assume(v, make_equal(s, is_done, make_and(s, make_not(s, has_error), make_not(s, before_start))))
		assume(v, make_not(s, make_less(s, new_length, length)))
		assume(v, make_or(s, is_done, make_equal(s, new_length, length)))
		if is_longer {
			assume(v, make_or(s, make_not(s, is_done), make_less(s, position, new_length)))
			if builtin == .Inject {
				assume(v, make_or(s, make_not(s, is_done), make_less(s, length, new_length)))
			}
			is_longer = false // the size can overflow, then not even the allocator is set
		}
	case .Shrink:
		assume(v, make_not(s, make_less(s, length, new_length)))
		is_cut := FALSE
		if len(call.args) > 1 {
			wanted := index_term(v, values[1], v.procedure.types[call.args[1]])
			is_cut = make_and(s, make_less(s, wanted, length), make_not(s, make_less(s, wanted, zero)))
		}
		assume(v, make_or(s, is_cut, make_equal(s, new_length, length)))
	case .Reserve:
		capacity := index_term(v, values[1], v.procedure.types[call.args[1]])
		is_enough = make_not(s, make_less(s, array.fields[2].term, capacity))
		assume(v, make_or(s, make_less(s, capacity, zero), make_not(s, make_and(s, is_enough, has_error))))
		new_length = length
		changed.fields[1].term = length
		assume(v, make_or(s, has_error, make_not(s, make_less(s, new_capacity, capacity))))
	case .Resize:
		wanted := index_term(v, values[1], v.procedure.types[call.args[1]])
		is_enough = make_not(s, make_less(s, array.fields[2].term, wanted))
		assume(v, make_not(s, make_and(s, is_enough, has_error)))
		is_negative := make_less(s, wanted, zero)
		assume(v, make_or(s, has_error, make_equal(s, new_length, wanted) if is_negative == FALSE else
		                                make_or(s, is_negative, make_equal(s, new_length, wanted))))
		assume(v, make_or(s, make_not(s, has_error), make_equal(s, new_length, length)))
	}
	assume_nil_is_empty(v, changed, type)
	if is_longer {
		changed.fields[3].term = block.allocator
	} else if !proves(v, make_not(s, is_missing)) { // it stays without an allocator when nothing was needed
		new_allocator := make_symbol(s, .Int)
		stays_missing := make_and(s, make_and(s, is_missing, stays_nil), make_equal(s, new_allocator, zero))
		stays_missing = make_and(s, stays_missing, is_enough)
		assume(v, make_or(s, make_equal(s, new_allocator, block.allocator), stays_missing))
		changed.fields[3].term = new_allocator
	}
	if index >= 0 {
		lose_chunk(v, index, fmt.aprintf("`%s` may have moved it", text))
	}
	// `append` expects a part of the same array, these procedures read it after the old memory was freed.
	for arg, i in call.args[1:] if builtin == .Inject || builtin == .Assign else nil {
		if !is_index(builtin, i + 1) && is_spread(v, expr, arg, element_kind) {
			check_readable(v, arg, values[i + 1]) or_return
		}
	}
	block.pos, block.pointer, block.length = expr.pos, new_pointer, changed.fields[1].term
	for element in new_elements {
		block.value = add_element(v, block.value, element_type, element)
	}
	add_block(v, block)
	if tracks_elements(v, memory) {
		array_index := len(v.chunks) - 1
		replace_elements(v, array_index, length, OPAQUE, OPAQUE) // longer copies could have known more
		new_length = changed.fields[1].term
		start := length // of the added elements
		count := make_integer(s, i128(len(call.args) - 1 if builtin == .Append else len(call.args) - 2))
		is_spread_call := false
		for arg, i in call.args[1:] if adds_elements else nil {
			if !is_index(builtin, i + 1) && is_spread(v, expr, arg, element_kind) { // then it's the only one
				count, is_spread_call = values[i + 1].fields[1].term, true
			}
		}
		new_zeros := Element_Range{low = length, high = new_length}
		is_done := true
		#partial switch builtin {
		case .Append:
			new_zeros.high = length
		case .Inject, .Assign:
			is_done = decide(v, results[0].term)
			new_zeros.high = length
			if !is_done {
				break
			}
			start = position
			if decide(v, make_less(s, length, position)) {
				new_zeros.high = position
				assume(v, make_equal(s, new_length, make_add(s, position, count)))
			} else if builtin == .Inject {
				replace_elements(v, array_index, position, position, make_add(s, position, count))
				assume(v, make_equal(s, new_length, make_add(s, length, count)))
			} else {
				end := make_add(s, position, count)
				if decide(v, make_less(s, end, length)) {
					assume(v, make_equal(s, new_length, length))
				} else {
					assume(v, make_equal(s, new_length, end))
				}
				replace_elements(v, array_index, position, end, end)
			}
		case .Resize, .Shrink:
			if decide(v, make_less(s, new_length, length)) {
				replace_elements(v, array_index, new_length, OPAQUE, OPAQUE)
				new_zeros.high = length
			}
		}
		if !proves(v, make_equal(s, new_zeros.low, new_zeros.high)) {
			new_block := &v.chunks[array_index]
			new_block.ranges = slice.concatenate([][]Element_Range{new_block.ranges, {new_zeros}})
		}
		if adds_elements && is_done && !is_spread_call {
			elements := slice.clone_to_dynamic(v.chunks[array_index].elements)
			for element, i in new_elements { // `append` may have added only some of them, the others are behind the end
				append(&elements, Element{make_add(s, start, make_integer(s, i128(i))), element})
			}
			v.chunks[array_index].elements = elements[:]
		}
	}
	store(v, place, changed) or_return
	return results, true
}

// Returns an index to `chunks`. `text` says what needs it.
find_owned_arena :: proc(v: ^Verifier, allocator: Term, pos: tokenizer.Pos, text: string) -> (index: int, ok: bool) {
	index = find_arena(v, allocator)
	if index < 0 {
		fail(v, pos, "%s needs `%s`, which isn't proved%s", text, describe_chunk(v, {kind = .Arena, allocator = allocator}),
		     explain_missing(v, .Arena, allocator))
	}
	return index, index >= 0
}

reset_arena :: proc(v: ^Verifier, index: int, reason: string) {
	arena := v.chunks[index]
	ordered_remove(&v.chunks, index) // otherwise its memory would seem live
	append(&v.given, arena.allocator)
	invalidate(v, reason)
	append(&v.chunks, arena) // with the same `id`
}

eval_place :: proc(v: ^Verifier, expr: ^ast.Expr) -> (place: Place, ok: bool) {
	#partial switch e in expr.derived_expr {
	case ^ast.Paren_Expr:
		return eval_place(v, e.expr)
	case ^ast.Ident:
		if e.name == "_" {
			return {}, true
		}
		entity := find_entity(v.p, v.procedure.file, e.pos.offset)
		pointer := find_global(v, entity) if entity in v.p.globals else find_local(v, entity).pointer
		if pointer != OPAQUE {
			return {entity = -1, pointer = pointer, type = v.procedure.types[expr], expr = expr}, true
		}
		return {entity = entity, expr = expr}, true
	case ^ast.Deref_Expr:
		pointer := eval(v, e.expr) or_return
		return {entity = -1, pointer = pointer.term, type = v.procedure.types[expr], expr = expr}, true
	case ^ast.Index_Expr:
		element := Place_Field{-1, v.procedure.types[expr], OPAQUE}
		type := v.procedure.types[e.expr]
		array := array_type(v.p, type)
		if array != "" && pointed_type(v.p, type) == "" {
			place = eval_place(v, e.expr) or_return
			element.at = check_index(v, e, make_integer(v.solver, array_length(array))) or_return
			place.fields, place.expr = slice.concatenate([][]Place_Field{place.fields, {element}}), expr
			return place, true
		}
		if array != "" {
			pointer := eval(v, e.expr) or_return
			place = {entity = -1, pointer = pointer.term, type = array, expr = expr}
			element.at = check_index(v, e, make_integer(v.solver, array_length(array))) or_return
		} else {
			value, source := eval_sliced(v, e.expr) or_return
			place = {entity = -1, pointer = data_pointer(value), expr = expr}
			place.type = memory_type(v.p, indexed_type(v.p, type))
			element.at = check_index(v, e, value.fields[1].term) or_return
			check_sliced(v, source, value, {e.index}) or_return
		}
		place.fields = slice.clone([]Place_Field{element})
		return place, true
	case ^ast.Selector_Expr:
		struct_type := v.procedure.types[e.expr]
		if pointed := pointed_type(v.p, struct_type); pointed != "" {
			pointer := eval(v, e.expr) or_return
			place = {entity = -1, pointer = pointer.term, type = pointed}
			struct_type = pointed
		} else {
			place = eval_place(v, e.expr) or_return
		}
		fields := slice.clone_to_dynamic(place.fields)
		append(&fields, Place_Field{field_index(v.p, struct_type, e.field.name), v.procedure.types[expr], OPAQUE})
		place.fields, place.expr = fields[:], expr
		return place, true
	}
	unreachable()
}

store :: proc(v: ^Verifier, place: Place, value: Value) -> (ok: bool) {
	// `reason` says why ownership of elements is lost when an index isn't known.
	replace :: proc(
		v: ^Verifier, old: Value, type: string, fields: []Place_Field, value: Value, pos: tokenizer.Pos, reason: string,
	) -> (changed: Value, ok: bool) {
		if len(fields) == 0 {
			return value, true
		}
		old, index := old, fields[0].index
		if index < 0 {
			element := make_value(v, fields[0].type, is_zero = true)
			if old.term != ARRAY {
				old = make_value(v, type) // likewise
			}
			if old.array != 0 && fields[0].at != OPAQUE && len(fields) > 1 {
				element, _ = take_element(v, array_chunk(v, old) or_return, fields[0].at, pos) or_return
				unfold_element(v, element) or_return
			}
			element = replace(v, element, fields[0].type, fields[1:], value, pos, reason) or_return
			return change_element(v, old, fields[0].type, fields[0].at, element, pos, reason)
		}
		if index >= len(old.fields) {
			old = make_value(v, type) // the type of the field could be unknown
		}
		if index >= len(old.fields) {
			return old, true // nothing is known about it, so nothing changes
		}
		new_value := Value{term = OPAQUE, fields = slice.clone(old.fields)}
		new_value.fields[index] = replace(v, old.fields[index], fields[0].type, fields[1:], value, pos, reason) or_return
		return new_value, true
	}

	if place.expr == nil {
		return true
	}
	type := place.fields[len(place.fields) - 1].type if len(place.fields) > 0 else
	        place.type if place.entity < 0 else v.procedure.types[place.expr]
	text := fmt.aprintf("elements of `%s` are" if place.is_iterated else "`%s` is", expr_text(v, place.expr))
	if place.entity < 0 {
		block, fields := access(v, place) or_return
		if block.kind == .Shared && is_region(v, block.allocator) {
			if !is_plain(v.p, type) {
				is_loan := find_loan(v, block.allocator) >= 0
				fail(v, place.expr.pos,
				     "%s in memory which %s, so just numbers, booleans and enumerations can be stored there", text,
				     "is only borrowed" if is_loan else "the caller only keeps live")
				return
			}
			forget_borrowed_numbers(v, reach_of(v, block.allocator))
			return true
		}
		if block.kind == .Shared {
			allocator := describe_term(v, block.allocator)
			purpose := fmt.aprintf("%s in memory from `%s`, so it can contain only pointers `in %s`", text, allocator, allocator)
			if block.allocator == v.forever {
				purpose = fmt.aprintf("%s in a global variable, so it can contain only pointers to memory which is never freed",
				                      text)
			}
			return check_shared(v, value, type, block.allocator, place.expr.pos, purpose)
		}
		id := block.id
		lost_reason := fmt.aprintf("%s changed at an unknown index", text)
		if tracks_elements(v, block.type) && len(fields) > 0 {
			if fields[0].at == OPAQUE {
				block.elements, block.ranges = nil, nil
				block.lost_ranges = lost_reason
			} else {
				element, i := take_element(v, chunk_index(v, id), fields[0].at, place.expr.pos) or_return
				if len(fields) > 1 {
					unfold_element(v, element) or_return
				}
				element = replace(v, element, fields[0].type, fields[1:], value, place.expr.pos, lost_reason) or_return
				block = &v.chunks[chunk_index(v, id)]
				block.elements = slice.clone(block.elements)
				block.elements[i].value = element
				fields = slice.clone(fields) // `value` of the block is for all elements
				for &field in fields {
					field.at = OPAQUE
				}
				lost_reason = ""
			}
		}
		changed := replace(v, block.value, block.type, fields, value, place.expr.pos, lost_reason) or_return
		block = &v.chunks[chunk_index(v, id)]
		block.value = changed
		if !is_plain(v.p, type) {
			end_loans(v, block^, fmt.aprintf("`%s` was changed", expr_text(v, place.expr)))
		}
		return true
	}
	local := find_local(v, place.entity)
	changed := replace(v, local.value, local.type, place.fields, value, place.expr.pos,
	                   fmt.aprintf("%s changed at an unknown index", text)) or_return
	local = find_local(v, place.entity)
	local.value = changed
	return true
}

// Deferred statements can see the result, but they can't change what is returned.
store_result :: proc(v: ^Verifier, index: int, value: Value) {
	result := v.procedure.results[index]
	if result.name == "" {
		return
	}
	local := find_local(v, result.entity)
	if chunk := find_variable(v, local); chunk >= 0 {
		v.chunks[chunk].value = value
		end_loans(v, v.chunks[chunk], fmt.aprintf("`%s` was changed", result.name))
	} else if local.pointer == OPAQUE {
		local.value = value
	}
}

// Its variables stay in `v.locals` after `return`, there they are useful for messages.
exec_block :: proc(v: ^Verifier, stmts: []^ast.Stmt, end: tokenizer.Pos) -> (flow: Flow, ok: bool) {
	Deferred :: struct {
		stmt:     ^ast.Stmt,
		contexts: []Value,
		guard:    Maybe(Term), // `stmt` is a guard, whose end frees everything allocated since then from this allocator
	}
	visible, hidden, contexts := len(v.locals), len(v.hidden), v.contexts
	deferred: [dynamic]Deferred
	for stmt in stmts {
		if defer_stmt, is_defer := stmt.derived_stmt.(^ast.Defer_Stmt); is_defer {
			append(&deferred, Deferred{defer_stmt.stmt, v.contexts, nil})
			continue
		}
		flow, ok = exec_stmt(v, stmt)
		if v.guard != nil {
			append(&deferred, Deferred{stmt, v.contexts, v.guard})
			v.guard = nil
		}
		if !ok {
			flow = v.jump.? or_return
			v.jump = nil
			append(&v.chunks, ..v.hidden[hidden:]) // it could have been in a header of a loop
			resize(&v.hidden, hidden)
		}
		if flow.kind != .Next {
			break
		}
	}
	pos := v.pos if flow.kind == .Return else end
	#reverse for stmt in deferred {
		v.contexts = stmt.contexts
		if allocator, is_guard := stmt.guard.?; is_guard {
			// Older memory stays live, but it isn't known which one it is, so everything is lost.
			v.pos = pos
			text := fmt.aprintf("end of the block with `%s`", expr_text(v, stmt.stmt.derived_stmt.(^ast.Expr_Stmt).expr))
			trace(v, "%s", text, is_heading = true)
			reset_arena(v, find_owned_arena(v, allocator, pos, text) or_return, text)
			continue
		}
		exec_stmt(v, stmt.stmt) or_return // it can't jump out
	}
	v.contexts = contexts // changes are visible only in the block
	v.pos = pos
	end_locals(v, visible) or_return
	if flow.kind != .Return {
		resize(&v.locals, visible)
	}
	return flow, true
}

exec_stmt :: proc(v: ^Verifier, stmt: ^ast.Stmt) -> (flow: Flow, ok: bool) {
	if stmt == nil {
		return {}, true
	}
	v.pos = stmt.pos
	v.unfoldings = 0
	was_unchecked := v.unchecked
	if .No_Bounds_Check in stmt.state_flags {
		v.unchecked = true
	} else if .Bounds_Check in stmt.state_flags {
		v.unchecked = false
	}
	is_unchecked := v.unchecked
	#partial switch _ in stmt.derived_stmt {
	case ^ast.Block_Stmt, ^ast.Empty_Stmt:
	case:
		trace(v, "%s", code_at(v, v.pos), is_heading = true)
		trace_state(v)
	}
	visible := len(v.locals)
	#partial switch s in stmt.derived_stmt {
	case ^ast.Empty_Stmt:

	case ^ast.Block_Stmt:
		flow = exec_block(v, s.stmts, s.close) or_return

	case ^ast.Expr_Stmt:
		eval(v, s.expr) or_return

	case ^ast.Value_Decl:
		if !s.is_mutable {
			break
		}
		values, types := eval_list(v, s.values, len(s.names)) or_return
		for name, i in s.names {
			ident := name.derived_expr.(^ast.Ident)
			if ident.name == "_" {
				continue
			}
			entity := find_entity(v.p, v.procedure.file, ident.pos.offset, is_definition = true)
			type := v.p.semantics.types[v.p.semantics.entities[entity].type]
			value := convert(v, values[i], types[i], type) if len(values) > 0 else make_value(v, type, is_zero = true)
			add_local(v, entity, value)
		}

	case ^ast.Assign_Stmt:
		if param := context_param(s.lhs[0]); param >= 0 {
			value := eval(v, s.rhs[0]) or_return
			v.contexts = slice.clone(v.contexts)
			v.contexts[param] = convert(v, value, v.procedure.types[s.rhs[0]], v.procedure.types[s.lhs[0]])
			break
		}
		// The compiler finds addresses first, then it evaluates the right side and stores the values at the end.
		places := make([]Place, len(s.lhs))
		old: Value // for operators such as `+=`, they have one operand
		for lhs, i in s.lhs {
			places[i] = eval_place(v, lhs) or_return
			if s.op.kind != .Eq {
				old = read_place(v, places[i], v.procedure.types[lhs]) or_return
			}
		}
		values, types := eval_list(v, s.rhs, len(s.lhs)) or_return
		for place, i in places {
			if place.expr == nil {
				continue
			}
			type := v.procedure.types[place.expr]
			value: Value
			if s.op.kind == .Eq {
				value = convert(v, values[i], types[i], type)
			} else { // `+=` and others are in the same order as `+`
				operator := tokenizer.Token_Kind(int(tokenizer.Token_Kind.Add) + int(s.op.kind) - int(tokenizer.Token_Kind.Add_Eq))
				value = calculate(v, operator, old, values[i], type)
			}
			store(v, place, value) or_return
		}

	case ^ast.If_Stmt:
		exec_stmt(v, s.init) or_return
		condition := eval(v, s.cond) or_return
		flow = exec_stmt(v, s.body if decide(v, condition.term) else s.else_stmt) or_return

	case ^ast.Switch_Stmt:
		exec_stmt(v, s.init) or_return
		tag := Value{term = TRUE}
		tag_type := "bool"
		if s.cond != nil {
			tag = eval(v, s.cond) or_return
			tag_type = v.procedure.types[s.cond]
		}
		clauses := s.body.derived_stmt.(^ast.Block_Stmt).stmts
		selected, default := -1, -1
		search: for clause_stmt, i in clauses {
			clause := clause_stmt.derived_stmt.(^ast.Case_Clause)
			if len(clause.list) == 0 {
				default = i // it's used only when no other case matches
			}
			for expr in clause.list { // they are evaluated until one matches
				condition: Term
				if low, high, includes_high, is_range := range_bounds(expr); is_range {
					low_value, high_value := eval(v, low) or_return, eval(v, high) or_return
					low_type, high_type := v.procedure.types[low], v.procedure.types[high]
					check_compared_strings(v, tag, low_value, s.cond, low) or_return
					check_compared_strings(v, tag, high_value, s.cond, high) or_return
					above := compare(v, .Gt_Eq, tag, low_value, tag_type, low_type)
					below := compare(v, .Lt_Eq if includes_high else .Lt, tag, high_value, tag_type, high_type)
					condition = make_and(v.solver, above.term, below.term)
				} else {
					value := eval(v, expr) or_return
					check_compared_strings(v, tag, value, s.cond, expr) or_return
					condition = compare(v, .Cmp_Eq, tag, value, tag_type, v.procedure.types[expr]).term
				}
				if decide(v, condition) {
					selected = i
					break search
				}
			}
		}
		if selected < 0 {
			selected = default
		}
		for i := selected; i >= 0; i += 1 {
			flow = exec_block(v, clauses[i].derived_stmt.(^ast.Case_Clause).body, clauses[i].end) or_return
			if flow.kind != .Fallthrough {
				break
			}
			flow, v.unchecked = {}, is_unchecked
		}
		if flow.kind == .Break {
			label := s.label.derived_expr.(^ast.Ident).name if s.label != nil else ""
			if flow.label == "" || flow.label == label {
				flow = {}
			}
		}

	case ^ast.For_Stmt:
		exec_stmt(v, s.init) or_return
		flow = exec_loop(v, s) or_return

	case ^ast.Range_Stmt:
		flow = exec_loop(v, s) or_return

	case ^ast.Return_Stmt:
		if len(s.results) == 0 {
			return {kind = .Return, results = named_results(v)}, true
		}
		values, types := eval_list(v, s.results, len(v.procedure.results)) or_return
		for &value, i in values {
			value = convert(v, value, types[i], v.procedure.results[i].type)
			store_result(v, i, value)
		}
		v.pos = s.pos
		return {kind = .Return, results = values}, true

	case ^ast.Branch_Stmt:
		#partial switch s.tok.kind {
		case .Break:
			flow.kind = .Break
		case .Continue:
			flow.kind = .Continue
		case .Fallthrough:
			flow.kind = .Fallthrough
		}
		if s.label != nil {
			flow.label = s.label.derived_expr.(^ast.Ident).name
		}

	case:
		unreachable()
	}
	#partial switch _ in stmt.derived_stmt {
	case ^ast.Value_Decl, ^ast.Assign_Stmt: // memory of `&T{...}` stays until the end of the block
	case:
		end_locals(v, visible) or_return
		if flow.kind != .Return {
			resize(&v.locals, visible)
		}
	}
	if flow.kind == .Next { // otherwise deferred statements are executed in the same way as the jump
		v.unchecked = was_unchecked
	}
	return flow, true
}

// Executes one iteration which represents all of them, or continues after the loop.
exec_loop :: proc(v: ^Verifier, stmt: ^ast.Stmt) -> (flow: Flow, ok: bool) {
	cond: ^ast.Expr
	post, body: ^ast.Stmt
	range: ^ast.Range_Stmt
	low, high: ^ast.Expr // of `for i in low ..< high`
	low_value: Value
	includes_high, is_interval: bool
	iterator: ^ast.Expr // `next(&it)` of `for x in next(&it)`
	array: Iterated_Array // of other range loops
	is_unchecked := v.unchecked
	#partial switch s in stmt.derived_stmt {
	case ^ast.For_Stmt:
		cond, post, body = s.cond, s.post, s.body
	case ^ast.Range_Stmt:
		if is_unchecked && len(s.unroll_args) > 1 { // `tail=.None` would silently skip the last iterations
			stop_unsupported(v, s.pos, "`tail` of `#unroll` with `#no_bounds_check`")
			return
		}
		range, body = s, s.body
		low, high, includes_high, is_interval = range_bounds(s.expr)
		if is_interval {
			low_value = eval(v, low) or_return
		} else if is_iterator(v.p, v.procedure, s.expr) {
			iterator = s.expr
		} else {
			array = eval_iterated(v, s.expr) or_return
		}
	}
	loop: ^Loop
	for &l in v.procedure.loops {
		if l.stmt == stmt {
			loop = &l
		}
	}
	invariants := loop.proof.invariants if loop.proof != nil else nil
	position := OPAQUE // see `Path_Root`, before the loop first
	if range != nil && iterator == nil {
		position = low_value.term if is_interval else make_integer(v.solver, 0)
	}
	params := slice.clone(v.params) // invariants mean the current values of `context`
	copy(params[len(params) - len(v.contexts):], v.contexts)
	consume_invariants :: proc(
		v: ^Verifier, invariants: []^Assertion, params: []Value, sources: []Loop_Source, kept: ^[dynamic]Kept_Allocator,
		position: Term, is_first: bool,
	) -> (ok: bool) {
		scope := Scope{params = params, results = named_results(v), old = v.old, sources = sources, kept = kept^}
		scope.position, scope.keeps_kept = position, !is_first
		place := "before the loop" if is_first else "after each iteration"
		for invariant in invariants {
			v.unfoldings = 0
			scope.purpose = fmt.aprintf("invariant `%s` must hold %s", assertion_text(invariant), place)
			trace(v, "check: %s", scope.purpose)
			consume(v, &scope, invariant) or_return
		}
		kept^ = scope.kept
		return true
	}

	v.pos = stmt.pos
	sources: [dynamic]Loop_Source
	kept: [dynamic]Kept_Allocator
	scope := Scope{params = params, results = named_results(v), old = v.old}
	for invariant in invariants {
		v.unfoldings = 0
		add_loop_sources(v, &scope, &sources, invariant) or_return
	}
	consume_invariants(v, invariants, params, sources[:], &kept, position, is_first = true) or_return
	invalidate(v, "invariants own `arena`, so an iteration can reset it")
	for source in sources {
		check_loop_source(v, source) or_return
	}

	trace(v, "any iteration starts here, it can use only variables and memory from the invariants")

	// The body can use only memory from the invariants, because other iterations could have lost the rest.
	// Variables can't be lost, so every iteration must keep those which were owned before the loop.
	for &local in v.locals {
		v.unfoldings = 0
		find_variable(v, &local) // it may be in a predicate
	}
	hidden := len(v.hidden)
	variables_in_memory: [dynamic]Chunk
	for chunk in v.chunks {
		append(&variables_in_memory if chunk.kind == .Block && chunk.allocator == v.stack else &v.hidden, chunk)
	}
	clear(&v.chunks)
	append(&v.chunks, ..variables_in_memory[:])
	for loan in v.loans {
		forget_borrowed_numbers(v, loan.reach) // other iterations could have changed them
	}
	clear(&v.origins) // they could have also freed the memory

	Finder :: struct {
		v:              ^Verifier,
		entities:       [dynamic]int, // of assigned variables
		changes_memory: bool,
	}
	finder := Finder{v = v}
	visitor := ast.Visitor {
		visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			finder := (^Finder)(visitor.data)
			#partial switch n in node.derived {
			case ^ast.Proc_Lit:
				return nil
			case ^ast.Call_Expr:
				call := finder.v.procedure.calls[n] or_break
				finder.changes_memory ||= call.callee.builtin != .Assert
				array := changed_array(call) if call.callee.builtin in ARRAY_BUILTINS else nil
				entity := root_entity(finder.v, array) if array != nil else -1
				if entity >= 0 && entity not_in finder.v.p.globals {
					append(&finder.entities, entity)
				}
			case ^ast.Assign_Stmt:
				for lhs in n.lhs {
					if context_param(lhs) >= 0 {
						continue
					}
					entity := root_entity(finder.v, lhs)
					if entity >= 0 && entity not_in finder.v.p.globals {
						append(&finder.entities, entity)
					} else {
						finder.changes_memory = true
					}
				}
			}
			return visitor
		},
		data = &finder,
	}
	ast.walk(&visitor, body)
	if cond != nil {
		ast.walk(&visitor, cond)
	}
	if high != nil {
		ast.walk(&visitor, high)
	}
	if iterator != nil {
		ast.walk(&visitor, iterator)
	}
	if post != nil {
		ast.walk(&visitor, post)
	}
	for source in sources { // invariants mean its current value, but `region` is from before the loop
		entity := -1
		#partial switch source.path.root {
		case .Local:
			entity = source.path.index
		case .Result:
			entity = v.procedure.results[source.path.index].entity
		}
		if entity < 0 {
			continue
		}
		local := find_local(v, entity)
		is_changed := slice.contains(finder.entities[:], entity)
		if local.pointer != OPAQUE && (is_changed || finder.changes_memory) {
			is_changed = find_variable(v, local, is_whole = false) < 0 || // it's owned by the invariants
			             slice.contains(v.changed[:], Changed_Variable{stmt, entity})
		}
		if is_changed {
			fail(v, v.pos, "the loop can change `%s`, but `p via x` in invariants needs `x` which stays the same, for example another " +
			     "variable, or `param(x)` for a parameter `x`", local.name)
			return
		}
	}

	// Pointers in variables in memory are supposed to stay the same. When it isn't true, the variable is added to
	// `v.changed` and the procedure is verified again.
	unchanged_variables: [dynamic]Local // with values from the beginning of an iteration
	for &local in v.locals {
		is_assigned := slice.contains(finder.entities[:], local.entity)
		if is_assigned && local.pointer == OPAQUE {
			local.value = make_value(v, local.type)
			if _, kind := resolve_type(v.p, local.type); kind == .Dynamic { // for messages, invariants can still own it
				reason := fmt.aprintf("the loop changes `%s`, so an invariant like `owns %s` is needed", local.name, local.name)
				append(&v.lost, Lost_Chunk{{kind = .Block, pointer = data_pointer(local.value)}, stmt.pos, reason})
			}
		}
		index := find_variable(v, &local, is_whole = false) if is_assigned || finder.changes_memory else -1
		if index < 0 {
			continue
		}
		block := &v.chunks[index]
		if slice.contains(v.changed[:], Changed_Variable{stmt, local.entity}) {
			end_loans(v, block^, fmt.aprintf("`%s` may be changed in the loop", local.name))
			block.value = make_value(v, local.type)
			continue
		}
		block.value = forget_numbers(v, block.value, local.type)
		append(&unchanged_variables, Local{entity = local.entity, value = block.value})
	}

	first_position := position
	if position != OPAQUE {
		position = make_symbol(v.solver, .Int)
		assume(v, make_not(v.solver, make_less(v.solver, position, first_position)))
		if len(range.vals) > 0 {
			variable, _ := range.vals[1 if !is_interval && len(range.vals) > 1 else 0].derived_expr.(^ast.Ident)
			if variable != nil && variable.name != "_" {
				is_index := is_interval || len(range.vals) > 1
				name := variable.name if is_index else fmt.aprintf("index(%s)", variable.name)
				append(&v.positions, Position{position, name})
			}
		}
		if array.is_slice {
			assume(v, make_not(v.solver, make_less(v.solver, array.length, position)))
		}
	}
	scope = {params = params, results = named_results(v), old = v.old, sources = sources[:], kept = kept, keeps_kept = true}
	scope.position = position
	for invariant in invariants {
		trace(v, "assume: invariant `%s` holds", assertion_text(invariant))
		produce(v, &scope, invariant) or_return
	}
	// The compiler reads the pointer of the slice again before each iteration, but it remembers the length. Every iteration
	// must therefore keep the slice.
	keeps_slice := array.slice_source.expr != nil && finder.changes_memory
	if keeps_slice {
		v.unfoldings = 0
		type := v.procedure.types[range.expr]
		root := root_entity(v, range.expr)
		if root in v.p.globals { // others can change it too
			keeps_slice = false
		} else {
			value := read_place(v, array.slice_source, type) or_return
			for field, i in value.fields {
				assume(v, make_equal(v.solver, field.term, array.slice.fields[i].term))
			}
		}
	}
	is_entered := true
	if cond != nil {
		v.unfoldings = 0
		condition := eval(v, cond) or_return
		is_entered = decide(v, condition.term)
	}
	if is_interval {
		v.unfoldings = 0
		number_type := v.procedure.types[low]
		if len(range.vals) > 0 {
			if entity := range_variable(v.p, v.procedure.file, range.vals[0]); entity >= 0 {
				number_type = v.p.semantics.types[v.p.semantics.entities[entity].type]
			}
		}
		// `high` is evaluated before each iteration, but `..=` ends right after the last one.
		is_simple := false
		#partial switch _ in ast.unparen_expr(high).derived_expr {
		case ^ast.Ident, ^ast.Basic_Lit:
			is_simple = true
		}
		if includes_high && !is_simple && decide(v, make_symbol(v.solver, .Bool), "the last number was reached") {
			is_entered = false
		} else {
			high_value := eval(v, high) or_return
			number := make_value(v, number_type)
			if position != OPAQUE && !is_float(v.p, number_type) {
				number.term = position
			}
			above := compare(v, .Gt_Eq, number, low_value, number_type, v.procedure.types[low])
			below := compare(v, .Lt_Eq if includes_high else .Lt, number, high_value, number_type, v.procedure.types[high])
			is_inside := make_and(v.solver, above.term, below.term)
			is_entered = decide(v, is_inside)
			if is_entered {
				add_range_variables(v, range, number, make_symbol(v.solver, .Int))
			}
		}
	} else if iterator != nil {
		v.unfoldings = 0
		values := eval_values(v, iterator) or_return
		types := value_types(v.procedure, iterator)
		is_entered = decide(v, values[len(values) - 1].term)
		for variable, i in range.vals if is_entered else nil {
			if entity := range_variable(v.p, v.procedure.file, variable); entity >= 0 {
				type := v.p.semantics.types[v.p.semantics.entities[entity].type]
				add_local(v, entity, convert(v, values[i], types[i], type))
			}
		}
	} else if range != nil {
		v.unfoldings = 0
		if array.source.expr != nil {
			type := v.procedure.types[range.expr]
			value := read_place(v, array.source, type) or_return
			assume_nil_is_empty(v, value, type)
			array.element.pointer, array.length = data_pointer(value), value.fields[1].term
		}
		is_entered = decide(v, make_less(v.solver, position, array.length))
		if is_entered {
			next_element(v, range, array, position, finder.entities[:], finder.changes_memory && !keeps_slice) or_return
		}
	}
	if is_entered {
		flow = exec_stmt(v, body) or_return
		is_own := flow.label == "" || flow.label == loop.label
		if flow.kind == .Next || flow.kind == .Continue && is_own {
			v.unchecked = is_unchecked
			exec_stmt(v, post) or_return
			v.pos = stmt.pos
			if keeps_slice {
				v.unfoldings = 0
				value := read_place(v, array.slice_source, v.procedure.types[range.expr]) or_return
				block, _ := access(v, array.slice_source) or_return
				no_pointers_change := block.kind == .Shared && is_region(v, block.allocator) // they can't be stored there
				if !no_pointers_change && !proves_same(v, value, array.slice) {
					fail(v, range.expr.pos,
					     "`%s` may be changed in the loop, which would then read the new slice up to the old length, iterate " +
					     "over a copy", expr_text(v, range.expr))
					return
				}
			}
			if position != OPAQUE {
				position = make_add(v.solver, position, make_integer(v.solver, 1))
			}
			consume_invariants(v, invariants, params, sources[:], &kept, position, is_first = false) or_return
			for variable in variables_in_memory {
				is_kept := find_block(v, variable.pointer, variable.type) >= 0
				if !is_kept && (len(variable.split) > 0 || len(variable.parts) > 0) { // the same fields and elements can be missing
					index := find_block(v, variable.pointer, variable.type, is_whole = false)
					is_kept = index >= 0
					for field in v.chunks[index].split if index >= 0 else nil {
						is_kept &&= slice.contains(variable.split, field)
					}
					parts: for part in v.chunks[index].parts if index >= 0 else nil {
						for other in variable.parts {
							if part.pointer == other.pointer {
								continue parts
							}
						}
						is_kept = false
					}
				}
				if !is_kept {
					fail(v, v.pos, "`%s` must hold after each iteration, because it holds before the loop%s",
					     describe_chunk(v, variable), explain_missing(v, .Block, variable.pointer))
					return
				}
			}
			for unchanged in unchanged_variables {
				local := find_local(v, unchanged.entity)
				block := v.chunks[find_variable(v, local, is_whole = false)]
				is_same := proves_same_pointers(v, unchanged.value, block.value, block.type, block.split)
				if !is_same && !proves(v, FALSE) {
					trace(v, "the loop changes pointers in `%s`, so the verification starts again", local.name)
					append(&v.changed, Changed_Variable{stmt, local.entity})
					v.is_restarted = true
					return
				}
			}
			return {}, false
		}
		if flow.kind == .Break && is_own {
			flow = {}
		}
	}
	append(&v.chunks, ..v.hidden[hidden:])
	resize(&v.hidden, hidden)
	return flow, true
}

// The variable of a place, -1 when the place is in memory or it isn't a place.
root_entity :: proc(v: ^Verifier, place: ^ast.Expr) -> int {
	expr := place
	for {
		#partial switch e in expr.derived_expr {
		case ^ast.Paren_Expr:
			expr = e.expr
		case ^ast.Index_Expr:
			if _, kind := resolve_type(v.p, v.procedure.types[e.expr]); kind != .Array {
				return -1
			}
			expr = e.expr
		case ^ast.Selector_Expr:
			if pointed_type(v.p, v.procedure.types[e.expr]) != "" {
				return -1
			}
			expr = e.expr
		case ^ast.Ident:
			entity := find_entity(v.p, v.procedure.file, e.pos.offset)
			return entity if !slice.contains(v.procedure.references[:], entity) else -1
		case:
			return -1
		}
	}
}

// What `for x in xs` goes through.
Iterated_Array :: struct {
	is_slice: bool,
	type:     string, // of elements
	length:   Term,
	element:  Place, // any of them, when the array is in memory or in a variable
	source:   Place, // of a dynamic array, it's read again before each iteration, `expr` is nil when it can't change
	slice:    Value, // likewise of a slice from `slice_source`, every iteration must keep it
	slice_source: Place, // where the slice is in memory, its address is evaluated only once, `expr` is nil when it isn't there
	value:    Value, // of other arrays, such as results of calls
}

eval_iterated :: proc(v: ^Verifier, expr: ^ast.Expr) -> (array: Iterated_Array, ok: bool) {
	type := v.procedure.types[expr]
	definition := array_type(v.p, type)
	if definition == "" {
		value: Value
		_, kind := resolve_type(v.p, type)
		if kind == .Dynamic && (is_in_memory(v, expr) || is_dynamic_variable(v, expr)) {
			array.source = eval_place(v, expr) or_return
			value = make_value(v, type) // it's read later
		} else if kind == .Slice && is_in_memory(v, expr) {
			array.slice_source = eval_place(v, expr) or_return
			value = read_place(v, array.slice_source, type) or_return
			array.slice = value
		} else {
			value = eval(v, expr) or_return
		}
		array.is_slice = array.source.expr == nil
		array.type, array.length = element_type(v.p, type), value.fields[1].term
		array.element = {entity = -1, pointer = data_pointer(value), type = memory_type(v.p, type)}
	} else {
		array.type = element_type(v.p, definition)
		array.length = make_integer(v.solver, array_length(definition))
		root := root_entity(v, expr)
		is_variable := false
		if root >= 0 {
			kind := v.p.semantics.entities[root].kind
			is_variable = kind == .Parameter || kind == .Variable
		}
		if pointed_type(v.p, type) != "" {
			array.element = {entity = -1, pointer = (eval(v, expr) or_return).term, type = definition}
		} else if is_variable || is_in_memory(v, expr) {
			array.element = eval_place(v, expr) or_return // only once, elements aren't copied
		} else {
			array.value = eval(v, expr) or_return
			return array, true
		}
	}
	fields := [][]Place_Field{array.element.fields, {{-1, array.type, OPAQUE}}}
	array.element.fields, array.element.expr, array.element.is_iterated = slice.concatenate(fields), expr, true
	return array, true
}

// Returns -1 when the value isn't needed.
range_variable :: proc(p: ^Program, file: ^ast.File, variable: ^ast.Expr) -> int {
	ident, is_ident := variable.derived_expr.(^ast.Ident)
	if !is_ident {
		ident = variable.derived_expr.(^ast.Unary_Expr).expr.derived_expr.(^ast.Ident)
	}
	return find_entity(p, file, ident.pos.offset, is_definition = true) if ident.name != "_" else -1
}

// `element` is a number or an element of an array, `index` is its order.
add_range_variables :: proc(v: ^Verifier, range: ^ast.Range_Stmt, element: Value, index: Term) {
	assume(v, make_not(v.solver, make_less(v.solver, index, make_integer(v.solver, 0))))
	for variable, i in range.vals {
		if entity := range_variable(v.p, v.procedure.file, variable); entity >= 0 {
			if slice.contains(v.procedure.references[:], entity) {
				name := v.p.semantics.entities[entity].name
				type := v.p.semantics.types[v.p.semantics.entities[entity].type]
				append(&v.locals, Local{entity, name, type, {term = OPAQUE}, element.term, false, true})
			} else {
				add_local(v, entity, element if i == 0 else Value{term = index})
			}
		}
	}
}

// Prepares variables for an iteration over an array.
next_element :: proc(
	v: ^Verifier, range: ^ast.Range_Stmt, array: Iterated_Array, index: Term, assigned: []int, changes_memory: bool,
) -> (ok: bool) {
	// The compiler remembers only the length of a slice. The pointer is read again before each iteration, unless it's a new
	// slice.
	is_new := false
	iterated := uncopied_slice(v, range.expr) if array.is_slice else range.expr
	#partial switch _ in iterated.derived_expr {
	case ^ast.Call_Expr, ^ast.Slice_Expr, ^ast.Ternary_If_Expr, ^ast.Or_Return_Expr:
		is_new = true
	}
	if array.is_slice && !is_new {
		entity := root_entity(v, iterated)
		is_in_memory := entity < 0 || entity in v.p.changed_globals || slice.contains(v.procedure.pointed[:], entity)
		if is_in_memory && changes_memory || slice.contains(assigned, entity) {
			fail(v, range.expr.pos,
			     "`%s` may be changed in the loop, which would then read the new slice up to the old length, iterate " +
			     "over a copy", expr_text(v, range.expr))
			return
		}
	}

	array := array
	if array.element.expr != nil {
		array.element.fields = slice.clone(array.element.fields)
		array.element.fields[len(array.element.fields) - 1].at = index
	}
	element: Value
	entity := range_variable(v.p, v.procedure.file, range.vals[0]) if len(range.vals) > 0 else -1
	if array.element.expr == nil {
		element = read_fields(v, array.value, {{-1, array.type, index}}, array.type, range.expr.pos) or_return
	} else if slice.contains(v.procedure.references[:], entity) {
		element.term = address_of(v, array.element, fmt.aprintf("&%s", v.p.semantics.entities[entity].name)) or_return
	} else {
		element = read_place(v, array.element, array.type) or_return
	}
	add_range_variables(v, range, element, index)
	return true
}
