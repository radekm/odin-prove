package odin_prove

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import tool_format "core:odin/tool-format"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"

Variable :: struct {
	name:        string,
	type:        string,
	entity:      int, // -1 when it isn't exported
	default:     ^ast.Expr, // value of a parameter or a result, usually nil
	no_alias:    bool, // the parameter has `#no_alias`
	is_constant: bool, // it's `$T` or `$N`, so its value is known when the program is compiled
	is_variadic: bool, // `xs: ..int`, its type is `[]int`
}

Default_Kind :: enum {
	Unsupported,
	Unknown, // it contains no pointers, but its value isn't known
	Zero,
	Static, // made by the compiler, for example `#caller_location`
	Literal,
	Constant, // of the checked package
	Context, // `context.allocator` or a similar one
}

// Every procedure with a context has these as its last parameters, so contracts can use them too.
CONTEXT_PARAMS := []string{"context.allocator", "context.temp_allocator"}

is_context :: proc(param: Variable) -> bool {
	return slice.contains(CONTEXT_PARAMS, param.name)
}

// Returns an index to `CONTEXT_PARAMS`, -1 for other expressions.
context_param :: proc(expr: ^ast.Expr) -> int {
	selector, is_selector := ast.unparen_expr(expr).derived_expr.(^ast.Selector_Expr)
	if !is_selector {
		return -1
	}
	base, _ := ast.unparen_expr(selector.expr).derived_expr.(^ast.Implicit)
	if base == nil || base.tok.kind != .Context {
		return -1
	}
	index, _ := slice.linear_search(CONTEXT_PARAMS, strings.concatenate({"context.", selector.field.name}))
	return index
}

Loop :: struct {
	stmt:  ^ast.Stmt,
	label: string,
	proof: ^Loop_Proof, // nil when there are no invariants
}

// Procedures built into the verifier.
Builtin :: enum {
	None,
	New,
	Free,
	Free_All,
	Make,
	Delete,
	Copy,
	Temp_Guard,
	Make_Dynamic,
	Delete_Dynamic,
	Append,
	Clear,
	Pop,
	Pop_Safe,
	Remove,
	Remove_Range,
	Reserve,
	Resize,
	Append_Nothing,
	Inject,
	Assign,
	Shrink,
	Assert,
}

// They change a dynamic array through a pointer in the first argument.
ARRAY_BUILTINS :: bit_set[Builtin] {
	.Append, .Clear, .Pop, .Pop_Safe, .Remove, .Remove_Range, .Reserve, .Resize, .Append_Nothing, .Inject, .Assign, .Shrink,
}

Procedure :: struct {
	name:    string,
	entity:  int,
	file:    ^ast.File,
	lit:     ^ast.Proc_Lit,
	params:  []Variable, // the last ones can be `CONTEXT_PARAMS`
	results: []Variable, // unnamed ones have an empty name
	builtin: Builtin,
	proof:   ^Proc_Proof, // nil when there is none
	failed:  bool, // something was reported, so it isn't proved

	origin:   Source_Place, // of its name, `instance` is always -1, only for the checked package
	instance: ^Instance, // in which it is, usually nil

	keeps_garbage: bool, // new elements aren't zeroed, only for some of `builtin`

	returns_memory: bool, // some assertion in `ensures` has `returned`

	// Set by `bind_proc`, only for the checked package.
	loops:      [dynamic]Loop, // in the order of the source code
	types:      map[^ast.Expr]string, // of all expressions which are values
	calls:      map[^ast.Call_Expr]Call, // calls of `len` aren't there
	pointed:    [dynamic]int, // entities of local variables whose address is used
	references: [dynamic]int, // entities of `x` in `for &x in xs`
}

Call :: struct {
	callee: ^Procedure,
	args:   []^ast.Expr, // in the order of parameters, nil when the default value is used
	values: []^ast.Expr, // those of `args` which are in the code, in the order of evaluation
}

// Names which can be used in an assertion.
Names :: struct {
	proofs:      ^Proofs, // of the package
	params:      []Variable,
	results:     []Variable,
	has_results: bool, // otherwise they aren't known yet
	is_generic:  bool, // types depend on the use of the procedure
	in_loop:     bool, // it's an invariant, so unnamed results aren't known yet
	is_library:  bool, // constants of the checked package aren't visible
	constants:   map[string]Instance_Value, // `$N` of a generic procedure or predicate, types can be there too
	locals:      []Variable, // later ones hide earlier ones, `entity` is -1 when it has no value outside of the loop's body
	predicate:   ^Predicate, // the one whose body it is, or nil
	is_guarded:  bool, // memory owned by `predicate` precedes
	eaches:      []^Assertion, // those whose bodies it is in, the innermost one is the last

	// Variables of the loop which can be used in its invariants, empty when there are none. `loop_index` means the next
	// index or number, `loop_element` can be only in `index(x)`.
	loop_index:      string,
	loop_index_type: string,
	loop_element:    string,
}

// Binds names in the assertion and checks types.
bind_assertion :: proc(p: ^Program, names: ^Names, assertion: ^Assertion) -> (ok: bool) {
	is_element :: proc(names: ^Names, name: string) -> bool {
		for each in names.eaches {
			if each.element_name == name {
				return true
			}
		}
		return false
	}
	bind_constant :: proc(p: ^Program, path: ^Path, type, value: string) -> (ok: bool) {
		number, is_number := strconv.parse_int(value, 10)
		if !is_number || !is_integer(p, type) || len(path.steps) > 0 {
			report(p, .Error, path.pos, "`%s` isn't a variable or an integer constant with at most 64 bits", path_text(path^))
			return
		}
		path.root, path.index, path.types = .Number, number, slice.clone([]string{type})
		return true
	}
	bind_path :: proc(p: ^Program, names: ^Names, path: ^Path) -> (ok: bool) {
		if path.root != .Unbound {
			return true
		}
		if path.name == "context" && len(path.steps) > 0 && names.predicate == nil {
			path.name, path.steps = strings.concatenate({"context.", path.steps[0]}), path.steps[1:]
		}
		type := ""
		switch {
		case path.qualifier == .Param:
			for param, i in names.params {
				if param.name == path.name {
					path.root, path.index, type = .Param, i, param.type
				}
			}
			if path.root == .Unbound {
				report(p, .Error, path.pos, "`%s` isn't a parameter", path.name)
				return
			}
		case path.qualifier == .Result || path.name == "return":
			if !names.has_results {
				report(p, .Error, path.pos, "`return` can be used only in `ensures`")
				return
			}
			index := 0
			if is_number := path.name[0] <= '9'; is_number || path.qualifier == .None {
				if is_number {
					index = strconv.parse_int(path.name, 10) or_else max(int)
				}
				if index >= len(names.results) {
					report(p, .Error, path.pos, "`%s` doesn't exist, the number of results is %d", path_text(path^), len(names.results))
					return
				}
			} else {
				index = -1
				for result, i in names.results {
					if result.name == path.name {
						index = i
					}
				}
				if index < 0 {
					report(p, .Error, path.pos, "`%s` isn't a result", path.name)
					return
				}
			}
			if names.in_loop && names.results[index].name == "" {
				report(p, .Error, path.pos, "`%s` isn't known in the loop yet", path_text(path^))
				return
			}
			path.root, path.index, type = .Result, index, names.results[index].type
		case path.qualifier == .None && is_element(names, path.name):
			#reverse for each in names.eaches {
				if each.element_name == path.name {
					path.root, path.index, path.array = .Element, each.depth, &each.values[0]
					type = element_type(p, path.array.types[len(path.array.steps)])
					break
				}
			}
		case path.qualifier == .Index:
			if path.name != names.loop_element || names.loop_element == "" {
				report(p, .Error, path.pos, "`index` can be used only in invariants of a loop `for x in xs` and only with its `x`")
				return
			}
			path.root, type = .Position, "int"
		case path.name == names.loop_index && names.loop_index != "":
			path.root, type = .Position, names.loop_index_type
		case path.name == `""`:
			path.root, type = .Empty_String, "untyped string"
		case path.name == "nil":
			path.root, type = .Nil, "untyped nil"
		case:
			#reverse for local in names.locals {
				if local.name == path.name {
					if local.entity < 0 {
						report(p, .Error, path.pos, "`%s` has a value only in the body of the loop", path.name)
						return
					}
					if p.semantics.entities[local.entity].kind != .Variable {
						bind_constant(p, path, local.type, p.semantics.entities[local.entity].value) or_return
						return true
					}
					path.root, path.index, type = .Local, local.entity, local.type
					break
				}
			}
			if path.root == .Unbound {
				for param, i in names.params {
					if param.name == path.name {
						path.root, path.index, type = .Param, i, param.type
					}
				}
			}
			if path.root == .Unbound {
				for result, i in names.results {
					if result.name == path.name {
						if !names.has_results {
							report(p, .Error, path.pos, "`%s` is a result, `requires` and `borrows` can't use it", path.name)
							return
						}
						path.root, path.index, type = .Result, i, result.type
					}
				}
			}
			if constant, is_found := names.constants[path.name]; is_found && path.root == .Unbound {
				return bind_constant(p, path, constant.type, constant.constant)
			}
			if path.root == .Unbound && !names.is_library {
				entity, is_ambiguous := find_constant(p, path.name)
				if is_ambiguous {
					report(p, .Error, path.pos, "several constants are called `%s`", path.name)
					return
				}
				if entity >= 0 {
					constant := p.semantics.entities[entity]
					return bind_constant(p, path, p.semantics.types[constant.type], constant.value)
				}
			}
			if path.root == .Unbound {
				report(p, .Error, path.pos, "`%s` isn't a parameter, a result or a visible local variable", path.name)
				return
			}
		}

		path.types = make([]string, len(path.steps) + 1)
		path.types[0] = type
		for step, i in path.steps {
			next := ""
			found := false
			if step == "^" {
				definition, kind := resolve_type(p, type)
				if kind == .Pointer {
					next, found = definition[1:], true
				}
			} else {
				next, found = field_type(p, type, step)
			}
			if !found {
				definition, kind := resolve_type(p, type)
				if kind == .Pointer && step != "^" {
					_, kind = resolve_type(p, definition[1:])
				}
				reason := "which doesn't have it"
				if kind == .Unknown {
					reason = "whose definition isn't known, is ambiguous or isn't supported yet"
				}
				report(p, .Error, path.pos, "cannot use `%s` on type `%s`, %s", step, type, reason)
				return
			}
			if next == "" {
				report(p, .Error, path.pos, "the type of `%s` isn't known, for example because its declaration depends on the target", step)
				return
			}
			type = next
			path.types[i + 1] = type
		}
		return true
	}
	path_type :: proc(path: Path) -> string {
		return path.types[len(path.types) - 1]
	}
	check_length :: proc(p: ^Program, path: Path) -> (ok: bool) {
		#partial switch _, kind := resolve_type(p, path_type(path)); kind {
		case .Slice, .Dynamic, .Array, .String:
			return true
		}
		report(p, .Error, path.pos, "`%s` has no length, its type is `%s`", path_text(path), path_type(path))
		return
	}
	path_kind :: proc(p: ^Program, path: Path) -> Type_Kind {
		_, kind := resolve_type(p, path_type(path))
		return kind
	}

	for &value, i in assertion.values {
		visible := names^
		if i == 1 && (assertion.kind == .Owns || assertion.kind == .In || assertion.kind == .Live) {
			visible.eaches = nil // all elements are in the same memory
		}
		if value.is_old {
			if !names.has_results || names.predicate != nil {
				report(p, .Error, value.pos, "`old` can be used only in `ensures` and invariants")
				return
			}
			can_be_old := false
			switch assertion.kind {
			case .Equal, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal, .True, .False, .Predicate:
				can_be_old = true
			case .Owns:
				can_be_old = i == 0
			case .Live:
				can_be_old = i == 1
			case .And, .Or, .Each, .In, .Arena:
			}
			if !can_be_old {
				report(p, .Error, value.pos, "`old` can be used only in comparisons, after `owns`, in arguments of predicates and on " +
				       "the right side of `via` yet")
				return
			}
		}
		bind_path(p, &visible, &value) or_return
		if value.is_old && value.root != .Param {
			report(p, .Error, value.pos, "`%s` didn't exist at the beginning of the procedure, `old` can contain only parameters " +
			       "and memory behind them, `param(x)` is the parameter hidden by a local variable", value.name)
			return
		}
	}
	if assertion.kind == .Live && len(assertion.values) > 1 {
		source := assertion.values[1]
		if names.predicate != nil || !names.has_results {
			report(p, .Error, assertion.pos, "`via` can be used only in `ensures` and invariants")
			return
		}
		if kind := path_kind(p, source); kind == .Allocator {
			report(p, .Error, source.pos, "`via` can't be used with allocators, write `p in a` here")
			return
		} else if kind == .Nil || source.root == .Empty_String ||
		   is_plain(p, path_type(source)) && !(names.is_generic && is_plain(p, path_type(assertion.values[0]))) {
			report(p, .Error, source.pos, "expected a value with pointers, found type `%s`", path_type(source))
			return
		}
	}

	values := assertion.values
	each := names.eaches[len(names.eaches) - 1] if len(names.eaches) > 0 else nil
	allocator: ^Path
	switch assertion.kind {
	case .Or:
		for part in assertion.parts {
			was_guarded := names.is_guarded
			bind_assertion(p, names, part) or_return
			names.is_guarded = was_guarded
		}

	case .And:
		for part in assertion.parts {
			bind_assertion(p, names, part) or_return
		}
		if each != nil {
			parts: [dynamic]^Assertion
			for part in assertion.parts {
				if part.kind != .And || len(part.parts) > 0 { // others say nothing, see below
					append(&parts, part)
				}
			}
			assertion.parts = parts[:]
		}

	case .Each:
		if kind := path_kind(p, values[0]); kind != .Slice && kind != .Dynamic && kind != .Array {
			report(p, .Error, values[0].pos, "expected a slice or an array, found type `%s`", path_type(values[0]))
			return
		}
		body := assertion.parts[0]
		assertion.depth = len(names.eaches)
		assertion.owns_elements = assertion.low != nil || assertion.high != nil
		for part in body.parts if body.kind == .And else assertion.parts {
			assertion.owns_elements ||= part.kind != .Live && part.kind != .In
		}
		for bound in ([]^Path{assertion.low, assertion.high}) {
			if bound == nil {
				continue
			}
			if bound.is_old && !names.has_results {
				report(p, .Error, bound.pos, "`old` can be used only in `ensures` and invariants")
				return
			}
			bind_path(p, names, bound) or_return
			if bound.is_old && bound.root != .Param {
				report(p, .Error, bound.pos, "`%s` didn't exist at the beginning of the procedure", bound.name)
				return
			}
			if bound.is_length {
				check_length(p, bound^) or_return
				continue
			}
			if !is_integer(p, path_type(bound^)) {
				report(p, .Error, bound.pos, "expected an integer with at most 64 bits, found type `%s`", path_type(bound^))
				return
			}
		}
		inner := names^
		inner.eaches = slice.concatenate([][]^Assertion{names.eaches, {assertion}})
		inner.is_guarded ||= path_kind(p, values[0]) != .Array // when there is an element, its memory is owned
		bind_assertion(p, &inner, body) or_return
		if body.kind == .And && len(body.parts) == 0 {
			assertion^ = body^
			return true
		}
		if names.predicate == nil && len(names.eaches) == 0 { // others aren't bound yet, `bind_predicates` checks them
			check_elements_without_arena(p, body) or_return
		}

	case .Owns, .In, .Live:
		if each != nil {
			if assertion.kind == .Live && names.eaches[0].owns_elements {
				report(p, .Error, assertion.pos, "`via` and `live` can be only in a separate `each` about all elements")
				return
			}
			// Arrays can have no elements, then the body would say something which nobody has proved.
			if values[0].root != .Element || values[0].index != each.depth {
				report(p, .Error, values[0].pos, "`%s` isn't from `%s`, so this must be outside of `each`", path_text(values[0]),
				       each.element_name)
				return
			}
			for type in values[0].types[:len(values[0].steps)] {
				if pointed_type(p, type) != "" && !each.owns_elements {
					report(p, .Error, values[0].pos, "`%s` can't be read here, memory of elements isn't owned", path_text(values[0]))
					return
				}
			}
		}
		if assertion.kind == .Live && names.predicate != nil {
			report(p, .Error, assertion.pos, "`live` can't be used in predicates")
			return
		}
		if assertion.kind == .Live && !names.has_results {
			if !slice.contains(full_steps(p, values[0]), "^") {
				report(p, .Error, values[0].pos, "`live` is needed here only for values behind pointers from `owns`, like `live p^`")
				return
			}
		}
		if names.is_generic && assertion.kind != .Owns && is_plain(p, path_type(values[0])) {
			// There are no pointers, so it always holds.
			if assertion.kind == .Live {
				assertion^ = {kind = .And, pos = assertion.pos}
				return true
			}
			nil_path := Path{pos = values[0].pos, name = "nil", root = .Nil}
			nil_path.types = slice.clone([]string{"untyped nil"})
			values[0] = nil_path
		}
		#partial switch path_kind(p, values[0]) {
		case .Pointer, .Slice, .Dynamic, .String:
		case .Struct, .Array:
			if assertion.kind == .Owns || is_plain(p, path_type(values[0])) {
				report(p, .Error, values[0].pos, "expected a pointer, a slice or a string, found type `%s`", path_type(values[0]))
				return
			}
		case .Nil:
			if assertion.kind == .Owns {
				report(p, .Error, values[0].pos, "`nil` can't be owned")
				return
			}
		case:
			report(p, .Error, values[0].pos, "expected a pointer, a slice or a string, found type `%s`", path_type(values[0]))
			return
		}
		if assertion.kind != .Live && len(values) > 1 {
			allocator = &values[1]
		}
		names.is_guarded ||= assertion.kind == .Owns && path_kind(p, values[0]) == .Pointer // others can be `nil`

	case .Equal, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal:
		types: [2]string
		for value, i in values {
			types[i] = path_type(value)
			if value.is_length {
				check_length(p, value) or_return
				types[i] = "int"
			}
		}
		if is_integer(p, types[0]) && is_integer(p, types[1]) {
			for &type in types { // other aliases aren't exported, different names mean that one of the types is `distinct`
				type = "u8" if type == "byte" else type
			}
			for value, i in values {
				other := types[1 - i]
				if strings.has_prefix(types[i], "untyped ") {
					low, high, is_known := integer_range(p, other, word_bits = 64)
					if is_known && !(low <= i128(value.index) && i128(value.index) <= high) {
						report(p, .Error, value.pos, "`%s` isn't a value of type `%s`", path_text(value), other)
						return
					}
				} else if !strings.has_prefix(other, "untyped ") && types[i] != other {
					report(p, .Error, assertion.pos, "only integers of the same type can be compared, found types `%s` and `%s`",
					       types[0], types[1])
					return
				}
			}
			break
		}
		if assertion.kind != .Equal && assertion.kind != .Not_Equal || values[0].is_length || values[1].is_length {
			report(p, .Error, assertion.pos, "only integers with at most 64 bits can be compared here, found types `%s` and `%s`",
			       types[0], types[1])
			return
		}
		a, b := path_kind(p, values[0]), path_kind(p, values[1])
		CAN_BE_NIL :: bit_set[Type_Kind]{.Pointer, .Slice, .Dynamic, .String, .Enum}
		is_nil_comparison := a == .Nil && b in CAN_BE_NIL || b == .Nil && a in CAN_BE_NIL
		is_pointer_comparison := a == .Pointer && b == .Pointer &&
		                         is_same_type(p, path_type(values[0]), path_type(values[1]))
		is_empty_comparison := a == .String && b == .String &&
		                       (values[0].root == .Empty_String || values[1].root == .Empty_String)
		if !is_nil_comparison && !is_pointer_comparison && !is_empty_comparison {
			report(p, .Error, assertion.pos,
			       "only integers and pointers of the same type, pointers, slices, strings and enumerations with `nil` and " +
			       "strings with `\"\"` can be compared, found types `%s` and `%s`", path_type(values[0]), path_type(values[1]))
			return
		}

	case .True, .False:
		if path_kind(p, values[0]) != .Boolean {
			report(p, .Error, values[0].pos, "expected a boolean, found type `%s`", path_type(values[0]))
			return
		}

	case .Arena:
		if each != nil {
			report(p, .Error, assertion.pos, "`arena` can't be inside `each`")
			return
		}
		if len(values) != 1 {
			report(p, .Error, assertion.pos, "`arena` needs one argument, there are %d", len(values))
			return
		}
		allocator = &values[0]

	case .Predicate:
		predicate := names.proofs.predicates[assertion.predicate_name]
		if predicate == nil {
			report(p, .Error, assertion.pos, "predicate `%s` doesn't exist", assertion.predicate_name)
			return
		}
		if len(values) != len(predicate.params) {
			report(p, .Error, assertion.pos, "predicate `%s` needs %d arguments, there are %d", predicate.name,
			       len(predicate.params), len(values))
			return
		}
		// Every cycle of predicates contains such a use, so their unfolding always ends.
		if names.predicate != nil && predicate.index >= names.predicate.index && !names.is_guarded {
			report(p, .Error, assertion.pos,
			       "`owns` must precede the use of predicate `%s`, which is recursive or declared later", predicate.name)
			return
		}
		if is_generic_predicate(predicate) {
			predicate = bind_instance(p, names, predicate, values) or_return
		}
		assertion.predicate = predicate
		for &value, i in values {
			param := predicate.params[i]
			_, param_kind := resolve_type(p, param.type)
			value_kind := path_kind(p, value)
			can_be_nil := param_kind == .Pointer || param_kind == .Slice || param_kind == .Dynamic
			is_literal := value_kind == .Nil && can_be_nil || value.root == .Empty_String && param_kind == .String
			if !is_literal && !is_same_type(p, path_type(value), param.type) {
				report(p, .Error, value.pos, "parameter `%s` of predicate `%s` has type `%s`, found `%s`", param.name,
				       predicate.name, param.type, path_type(value))
				return
			}
			if param_kind == .Allocator && value.is_old {
				report(p, .Error, value.pos, "`old` can't be used with allocators yet")
				return
			}
			if param_kind == .Allocator && names.predicate != nil && (value.root != .Param || len(value.steps) > 0) {
				report(p, .Error, value.pos, "allocators in a predicate must be its parameters")
				return
			}
			if param_kind == .Allocator && value.root == .Element {
				report(p, .Error, value.pos, "an allocator can't be read from an element yet")
				return
			}
		}
		if each != nil {
			is_about_element := false
			for value in values {
				is_about_element ||= value.root == .Element && value.index == each.depth
			}
			if !is_about_element {
				report(p, .Error, assertion.pos, "no argument of `%s` is from `%s`, so this must be outside of `each`", predicate.name,
				       each.element_name)
				return
			}
		}
	}

	if allocator != nil {
		if path_kind(p, allocator^) != .Allocator {
			report(p, .Error, allocator.pos, "expected an allocator, found type `%s`%s", path_type(allocator^),
			       ", memory reachable from a value is written as `p via x`" if assertion.kind == .In else "")
			return
		}
		if (each != nil || names.predicate != nil && names.is_generic) && values[0].root == .Nil {
			assertion^ = {kind = .And, pos = assertion.pos}
			return true
		}
		if names.predicate != nil && (allocator.root != .Param || len(allocator.steps) > 0) {
			report(p, .Error, allocator.pos, "allocators in a predicate must be its parameters")
			return
		}
	}
	return true
}

is_generic_predicate :: proc(predicate: ^Predicate) -> bool {
	for param in predicate.params {
		if strings.contains(param.type, "$") {
			return true
		}
	}
	return false
}

// Returns the version of a generic predicate for types of the values. It's bound when they are used for the first time.
bind_instance :: proc(p: ^Program, names: ^Names, predicate: ^Predicate, values: []Path) -> (instance: ^Predicate, ok: bool) {
	// Finds values of `$T` and `$N` in `type`, which has the form of `pattern`. Whether the rest is the same is checked later.
	infer :: proc(p: ^Program, args: ^map[string]string, pattern, type: string) -> (ok: bool) {
		if !strings.contains(pattern, "$") {
			return true
		}
		if pattern[0] == '$' {
			args[pattern[1:]] = type
			return true
		}
		if pattern[0] == '^' || pattern[0] == '[' {
			definition, _ := resolve_type(p, type)
			if definition == "" || definition[0] != pattern[0] {
				return
			}
			if pattern[0] == '^' {
				return infer(p, args, pattern[1:], definition[1:])
			}
			end, definition_end := strings.index_byte(pattern, ']'), strings.index_byte(definition, ']')
			if pattern[1] == '$' {
				if definition[1] < '0' || definition[1] > '9' {
					return
				}
				args[pattern[2:end]] = definition[1:definition_end]
			}
			return infer(p, args, pattern[end + 1:], definition[definition_end + 1:])
		}

		open := strings.index_byte(pattern, '(')
		instance := type
		for depth := 0; !strings.contains(instance, "(") && depth < 16; depth += 1 { // a distinct version or an alias
			entity := &p.semantics.entities[p.type_entities[instance] or_return]
			file := load_file(p, p.semantics.files[entity.file]) if entity.file >= 0 else nil
			declaration := find_declaration(file, entity.offset) if file != nil else {}
			if declaration.value == nil {
				return
			}
			if distinct_type, is_distinct := declaration.value.derived_expr.(^ast.Distinct_Type); is_distinct {
				declaration.value = distinct_type.type
			}
			instance = type_from_ast(p, file, declaration.value)
		}
		if !strings.has_prefix(instance, pattern[:open + 1]) {
			return
		}
		patterns := split_list(pattern[open + 1:len(pattern) - 1])
		types := split_list(instance[open + 1:len(instance) - 1])
		if len(patterns) != len(types) {
			return
		}
		for inner, i in patterns {
			infer(p, args, inner, types[i]) or_return
		}
		return true
	}

	args: map[string]string
	params := slice.clone(predicate.params)
	text := strings.builder_make()
	for &param, i in params {
		type := values[i].types[len(values[i].steps)] if values[i].root != .Empty_String else "string"
		pattern := param.type
		if type == "untyped nil" && strings.contains(pattern, "$") {
			report(p, .Error, values[i].pos, "types of generic predicate `%s` can't be found from `nil`", predicate.name)
			return
		}
		if !infer(p, &args, pattern, type) {
			report(p, .Error, values[i].pos, "parameter `%s` of predicate `%s` has type `%s`, found `%s`", param.name,
			       predicate.name, pattern, type)
			return
		}
		b := strings.builder_make()
		for start := 0; start < len(pattern); {
			end := start + 1
			is_declared := pattern[start] == '$'
			for end < len(pattern) && is_name_byte(pattern[end]) && (is_declared || is_name_byte(pattern[start])) {
				end += 1
			}
			name := pattern[start:end]
			if is_declared {
				name = name[1:]
				fmt.sbprintf(&text, "%s%s = %s", ", " if len(text.buf) > 0 else "", name, args[name])
			}
			strings.write_string(&b, args[name] or_else name)
			start = end
		}
		param.type = strings.to_string(b)
	}

	instance = predicate.instances[strings.to_string(text)]
	if instance != nil {
		return instance, !instance.failed
	}
	instance = new_clone(Predicate{pos = predicate.pos, name = predicate.name, index = predicate.index, params = params})
	instance.instance = new_clone(Instance{text = strings.to_string(text)})
	instance.body = clone_assertion(predicate.body)
	predicate.instances[instance.instance.text] = instance
	outer := p.instance
	p.instance = instance.instance
	inner := Names{proofs = names.proofs, params = params, predicate = instance, is_generic = true}
	for name, arg in args {
		if _, is_number := strconv.parse_int(arg, 10); is_number {
			inner.constants[name] = {"untyped integer", arg}
		}
	}
	instance.failed = !bind_assertion(p, &inner, instance.body)
	p.instance = outer
	if !instance.failed {
		append(&names.proofs.bound, instance)
		if names.predicate == nil { // all predicates which it uses are bound now
			instance.failed = !check_predicates(p, names.proofs)
		}
	}
	return instance, !instance.failed
}

// Reports predicates which own `arena` in the body of `each`.
check_elements_without_arena :: proc(p: ^Program, body: ^Assertion) -> (ok: bool) {
	for part in body.parts {
		check_elements_without_arena(p, part) or_return
	}
	for _, i in body.values if body.kind == .Predicate else nil {
		if owns_arena(body.predicate.body, i, always = false) {
			report(p, .Error, body.pos, "predicate `%s` owns `arena`, so it can't be inside `each`", body.predicate.name)
			return
		}
	}
	return true
}

// Binds predicates, those which are generic only when something uses them. Returns false when there was an error.
bind_predicates :: proc(p: ^Program, proofs: ^Proofs) -> (ok: bool) {
	// Replaces aliases in arguments of generic structures, because the export does it too.
	without_aliases :: proc(p: ^Program, type: string, depth := 16) -> string {
		if type != "" && (type[0] == '^' || type[0] == '[') {
			start := strings.index_byte(type, ']') + 1 if type[0] == '[' else 1
			return strings.concatenate({type[:start], without_aliases(p, type[start:], depth)})
		}
		if open := strings.index_byte(type, '('); open >= 0 {
			args := split_list(type[open + 1:len(type) - 1])
			for &arg in args {
				arg = without_aliases(p, arg, depth)
			}
			return strings.concatenate({type[:open + 1], strings.join(args, ", "), ")"})
		}
		index, is_declared := p.type_entities[type]
		if !is_declared || p.semantics.entities[index].file < 0 || p.types[type] == "" {
			return type
		}
		file := load_file(p, p.semantics.files[p.semantics.entities[index].file])
		declaration := find_declaration(file, p.semantics.entities[index].offset) if file != nil else {}
		if declaration.value == nil {
			return type
		}
		#partial switch _ in declaration.value.derived_expr {
		case ^ast.Struct_Type, ^ast.Enum_Type, ^ast.Distinct_Type, ^ast.Union_Type, ^ast.Bit_Field_Type, ^ast.Proc_Type:
			return type
		}
		replaced := type_from_ast(p, file, declaration.value)
		return replaced if replaced != "" else type
	}
	// Reports generic structures without arguments and wrong uses of `$T`.
	check_type :: proc(p: ^Program, predicate: ^Predicate, type: string, declared: ^[dynamic]string) -> (ok: bool) {
		for start := 0; start < len(type); {
			end := start + 1
			for end < len(type) && is_name_byte(type[end]) && (is_name_byte(type[start]) || type[start] == '$') {
				end += 1
			}
			name := type[start:end]
			if name[0] == '$' {
				if slice.contains(declared[:], name[1:]) {
					report(p, .Error, predicate.pos, "`%s` is declared twice, other uses are written as `%s`", name, name[1:])
					return
				}
				append(declared, name[1:])
			} else if is_name_byte(name[0]) && !slice.contains(declared[:], name) && name not_in p.types {
				is_instance := end < len(type) && type[end] == '('
				if name in p.generic_types && !is_instance {
					report(p, .Error, predicate.pos, "type `%s` is generic, it needs arguments like `%s($T)`", name, name)
					return
				}
				if is_instance && name not_in p.generic_types {
					report(p, .Error, predicate.pos, "`%s` isn't a known generic structure", name)
					return
				}
			}
			start = end
		}
		return true
	}

	ok = true
	predicates: [dynamic]^Predicate
	for _, predicate in proofs.predicates {
		append(&predicates, predicate)
	}
	slice.sort_by(predicates[:], proc(a, b: ^Predicate) -> bool {return a.index < b.index})
	for predicate in predicates {
		has_types := true
		declared: [dynamic]string // `$T`
		for &param, i in predicate.params {
			if !check_type(p, predicate, param.type, &declared) {
				has_types = false
				continue
			}
			if strings.contains(param.type, "(") {
				param.type = without_aliases(p, param.type)
			}
			if _, kind := resolve_type(p, param.type); kind == .Unknown && len(declared) == 0 {
				report(p, .Error, predicate.pos, "type `%s` of parameter `%s` isn't known, is ambiguous or isn't supported yet",
				       param.type, param.name)
				has_types = false
			}
			for other in predicate.params[:i] {
				if other.name == param.name {
					report(p, .Error, predicate.pos, "parameter `%s` is declared twice", param.name)
					has_types = false
				}
			}
		}
		if has_types && len(declared) > 0 {
			continue
		}
		names := Names{proofs = proofs, params = predicate.params, predicate = predicate}
		if !has_types || !bind_assertion(p, &names, predicate.body) {
			ok = false
		}
		append(&proofs.bound, predicate)
	}
	if !ok {
		proofs.checked_count = len(proofs.bound) // they can use the wrong ones
		return
	}
	return check_predicates(p, proofs)
}

// Finds errors which can be found only when all predicates used by the new ones are bound. Marks the wrong ones and returns
// false when there are some.
check_predicates :: proc(p: ^Program, proofs: ^Proofs) -> (ok: bool) {

	check_each :: proc(p: ^Program, assertion: ^Assertion) -> (ok: bool) {
		if assertion.kind == .Each {
			return check_elements_without_arena(p, assertion.parts[0])
		}
		ok = true
		for part in assertion.parts {
			ok &= check_each(p, part)
		}
		return
	}
	unchecked := proofs.bound[proofs.checked_count:]
	proofs.checked_count = len(proofs.bound)
	outer := p.instance
	defer p.instance = outer
	ok = true
	for predicate in unchecked {
		p.instance = predicate.instance
		predicate.failed ||= !check_each(p, predicate.body)
	}

	// A predicate which always needs itself would describe endless memory.
	can_end :: proc(p: ^Program, finite: []^Predicate, assertion: ^Assertion) -> bool {
		#partial switch assertion.kind {
		case .And:
			for part in assertion.parts {
				can_end(p, finite, part) or_return
			}
		case .Each:
			low, high := 0, 0 // elements which the array surely has
			if assertion.low != nil {
				low = assertion.low.index if assertion.low.root == .Number else max(int)
			}
			if assertion.high != nil {
				high = assertion.high.index if assertion.high.root == .Number else 0
			} else {
				array := assertion.values[0]
				if definition, kind := resolve_type(p, array.types[len(array.steps)]); kind == .Array {
					high = int(array_length(definition))
				}
			}
			return low >= high || can_end(p, finite, assertion.parts[0])
		case .Predicate:
			return slice.contains(finite, assertion.predicate)
		}
		return true // `or` can end with its comparison, other arrays can be empty
	}
	finite: [dynamic]^Predicate
	for count := -1; count < len(finite); {
		count = len(finite)
		for predicate in proofs.bound {
			if !slice.contains(finite[:], predicate) && can_end(p, finite[:], predicate.body) {
				append(&finite, predicate)
			}
		}
	}
	for predicate in unchecked {
		if !slice.contains(finite[:], predicate) {
			p.instance = predicate.instance
			report(p, .Error, predicate.pos, "predicate `%s` can never hold, it would need endless memory", predicate.name)
			predicate.failed = true
		}
		ok &&= !predicate.failed
	}
	return
}

// Returns nil when nothing about memory of `x` is returned to the caller by other assertions than `live x`.
find_returned :: proc(p: ^Program, procedure: ^Procedure, assertion: ^Assertion) -> ^Returned_Memory {
	// Whether the assertion is about `x` or about something in it.
	is_about :: proc(p: ^Program, assertion: ^Assertion, x: Path) -> bool {
		x_steps := full_steps(p, x)
		for path in assertion.values if assertion.kind == .Predicate else assertion.values[:1] {
			root, type := path.array^ if path.root == .Element else path, path.types[len(path.steps)]
			_, kind := resolve_type(p, type)
			if path.is_old || root.root != x.root || root.index != x.index || kind == .Allocator || is_plain(p, type) {
				continue
			}
			steps := full_steps(p, path)
			if slice.has_prefix(steps, x_steps) {
				return true
			}
			// `x` can also be a field of a structure in the assertion.
			if slice.has_prefix(x_steps, steps) && !slice.contains(x_steps[len(steps):], "^") {
				return true
			}
		}
		return false
	}
	collect :: proc(p: ^Program, found: ^[dynamic]^Assertion, assertion: ^Assertion, x: Path) {
		for part in assertion.parts if !assertion.owns_elements else nil {
			collect(p, found, part, x)
		}
		#partial switch assertion.kind {
		case .Each:
			if assertion.owns_elements && !slice.contains(found[:], assertion) && is_about(p, assertion, x) {
				append(found, assertion)
			}
		case .Owns, .In, .Live, .Predicate:
			if !slice.contains(found[:], assertion) && is_about(p, assertion, x) {
				append(found, assertion)
			}
		}
	}
	collect_required :: proc(p: ^Program, allocators: ^[dynamic]Path, assertion: ^Assertion, x: Path) {
		if assertion.kind == .And {
			for part in assertion.parts {
				collect_required(p, allocators, part, x)
			}
		}
		if assertion.kind == .In && is_about(p, assertion, x) {
			for path in assertion.values {
				if path.root != .Param || slice.contains(full_steps(p, path), "^") {
					return // it can have another value when the procedure returns
				}
			}
			append(allocators, assertion.values[1])
		}
	}

	found: [dynamic]^Assertion
	append(&found, assertion)
	allocators: [dynamic]Path
	places: [dynamic]int
	is_returned := false
	for i := 0; i < len(found); i += 1 {
		other := found[i]
		if other.kind != .Live {
			is_returned = true
			continue
		}
		if len(other.values) < 2 {
			continue
		}
		x := other.values[1]
		if x.is_old {
			is_returned ||= i > 0
			continue
		}
		for contract in procedure.proof.contracts {
			if contract.kind == .Requires {
				collect_required(p, &allocators, contract.assertion, x)
			} else {
				collect(p, &found, contract.assertion, x)
			}
		}
		for place, j in live_places(p, procedure) {
			if place.assertion == nil && is_place_in(p, place, x) && !slice.contains(places[:], j) {
				append(&places, j)
				is_returned ||= i > 0
			}
		}
	}
	if !is_returned && len(allocators) == 0 {
		return nil
	}
	return new_clone(Returned_Memory{found[1:], allocators[:], places[:]})
}

// Checks `x` in all `p via x`. It must be called after all contracts are bound.
check_live_sources :: proc(p: ^Program, procedure: ^Procedure, assertion: ^Assertion, in_loop := false) -> (ok: bool) {
	ok = true
	for part in assertion.parts {
		ok &= check_live_sources(p, procedure, part, in_loop)
	}
	if assertion.kind == .Live && len(assertion.values) > 1 {
		source := assertion.values[1]
		reads_memory := slice.contains(full_steps(p, source), "^")
		if !in_loop && !source.is_old {
			assertion.returned = find_returned(p, procedure, assertion)
			if assertion.returned != nil {
				procedure.returns_memory = true
				return
			}
		}
		for place in live_places(p, procedure) {
			if !is_place_in(p, place, source) {
				continue
			}
			if reads_memory && !source.is_old {
				report(p, .Error, source.pos, "`%s` is the current value, which isn't supported here yet, `old(%s)` is the one from " +
				       "the beginning of the procedure", path_text(source), path_text(source))
				return false
			}
			return
		}
		if in_loop && !reads_memory {
			return // the loop can borrow from any variable
		}
		report(p, .Error, source.pos,
		       "`%s` isn't a live parameter of `%s`, its field, or a value from `live` in `requires` or `borrows`%s",
		       path_text(source), procedure.name,
		       "" if in_loop || source.is_old else ", and nothing in `ensures` or `borrows` returns its memory")
		return false
	}
	return
}

bind_contracts :: proc(p: ^Program, procedure: ^Procedure, proofs: ^Proofs) -> (ok: bool) {
	ok = true
	for contract in procedure.proof.contracts {
		names := Names {
			proofs      = proofs,
			params      = procedure.params,
			results     = procedure.results,
			has_results = contract.kind == .Ensures,
			is_generic  = procedure.instance != nil,
			is_library  = p.exported[procedure.file.fullpath] == nil,
			constants   = procedure.instance.values if procedure.instance != nil else nil,
		}
		if !bind_assertion(p, &names, contract.assertion) {
			ok = false
		}
	}
	if !ok {
		return
	}
	for contract in procedure.proof.contracts {
		ok &= check_live_sources(p, procedure, contract.assertion)
	}
	return
}

// `lit` must be the value of the declaration of `entity`. Reports nothing.
make_procedure :: proc(
	p: ^Program, name: string, entity: int, file: ^ast.File, lit: ^ast.Proc_Lit,
) -> (procedure: ^Procedure, ok: bool) {
	make_variables :: proc(
		p: ^Program, file: ^ast.File, fields: ^ast.Field_List, types: []string,
	) -> (variables: []Variable, ok: bool) {
		list: [dynamic]Variable
		if fields != nil {
			for field in fields.list {
				for field_name in field.names {
					// Values of polymorphic parameters are written as `$T`.
					name := field_name
					poly, is_poly := name.derived_expr.(^ast.Poly_Type)
					if is_poly {
						name = poly.type
					}
					text := ""
					if ident, is_ident := name.derived_expr.(^ast.Ident); is_ident && ident.name != "_" {
						text = ident.name
					}
					entity := find_entity(p, file, name.pos.offset, is_definition = true)
					no_alias := .No_Alias in field.flags
					variable := Variable{name = text, entity = entity, default = field.default_value, no_alias = no_alias}
					variable.is_constant = is_poly
					if field.type != nil {
						_, variable.is_variadic = field.type.derived_expr.(^ast.Ellipsis)
					}
					append(&list, variable)
				}
				if len(field.names) == 0 {
					append(&list, Variable{entity = -1})
				}
			}
		}
		if len(list) != len(types) {
			return nil, false
		}
		for &variable, i in list {
			variable.type = types[i]
			if variable.is_variadic && strings.has_prefix(types[i], "..") {
				variable.type = strings.concatenate({"[]", types[i][2:]})
			}
		}
		return list[:], true
	}

	e := &p.semantics.entities[entity]
	if e.type < 0 {
		return nil, false
	}
	procedure = new_clone(Procedure{name = name, entity = entity, file = file, lit = lit})
	param_types, result_types := proc_types(p.semantics.types[e.type])
	if instance := p.instances[entity]; instance != nil {
		param_types, result_types = instance.params, instance.results
	}
	procedure.params = make_variables(p, file, lit.type.params, param_types) or_return
	procedure.results = make_variables(p, file, lit.type.results, result_types) or_return
	if e.pkg == "runtime" {
		switch e.name {
		case "new":
			procedure.builtin = .New
		case "mem_free":
			procedure.builtin = .Free
		case "mem_free_all":
			procedure.builtin = .Free_All
		case "make_slice", "non_zero_make_slice":
			procedure.builtin = .Make
		case "delete_slice", "delete_string":
			procedure.builtin = .Delete
		case "copy_slice", "copy_from_string":
			procedure.builtin = .Copy
		case "make_dynamic_array", "make_dynamic_array_len", "make_dynamic_array_len_cap", "non_zero_make_dynamic_array_len",
		     "non_zero_make_dynamic_array_len_cap":
			procedure.builtin = .Make_Dynamic
		case "delete_dynamic_array":
			procedure.builtin = .Delete_Dynamic
		case "append_elem", "append_elems", "append_elem_string", "append_string", "non_zero_append_elem",
		     "non_zero_append_elems", "non_zero_append_elem_string":
			procedure.builtin = .Append
		case "append_nothing_dynamic_array":
			procedure.builtin = .Append_Nothing
		case "inject_at_elem", "inject_at_elems", "inject_at_elem_string":
			procedure.builtin = .Inject
		case "assign_at_elem", "assign_at_elems", "assign_at_elem_string":
			procedure.builtin = .Assign
		case "clear_dynamic_array":
			procedure.builtin = .Clear
		case "pop_dynamic_array", "pop_front_dynamic_array":
			procedure.builtin = .Pop
		case "pop_safe_dynamic_array", "pop_front_safe_dynamic_array":
			procedure.builtin = .Pop_Safe
		case "ordered_remove_dynamic_array", "unordered_remove_dynamic_array":
			procedure.builtin = .Remove
		case "remove_range_dynamic_array":
			procedure.builtin = .Remove_Range
		case "reserve_dynamic_array", "non_zero_reserve_dynamic_array":
			procedure.builtin = .Reserve
		case "resize_dynamic_array", "non_zero_resize_dynamic_array":
			procedure.builtin = .Resize
		case "shrink_dynamic_array":
			procedure.builtin = .Shrink
		case "DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD":
			procedure.builtin = .Temp_Guard
		case "assert", "assert_contextless", "ensure", "ensure_contextless":
			procedure.builtin = .Assert
		}
		procedure.keeps_garbage = strings.has_prefix(e.name, "non_zero_") && procedure.builtin not_in bit_set[Builtin]{.Append, .Reserve}
	}
	if procedure.builtin == .None && strings.has_prefix(p.semantics.types[e.type], "proc(") { // others have no context
		_, kind := resolve_type(p, "Allocator")
		params := slice.clone_to_dynamic(procedure.params)
		for param_name in CONTEXT_PARAMS {
			type := "Allocator" if kind == .Allocator else ALLOCATOR_DEFINITION
			append(&params, Variable{name = param_name, type = type, entity = -1})
		}
		procedure.params = params[:]
	}
	return procedure, true
}

// Finds a constant in the scope of the checked package, `entity` is -1 when there is none.
find_constant :: proc(p: ^Program, name: string) -> (entity: int, is_ambiguous: bool) {
	find :: proc(p: ^Program, file: ^ast.File, stmts: []^ast.Stmt, name: string, found: ^[dynamic]int) {
		for stmt in stmts {
			#partial switch s in stmt.derived_stmt {
			case ^ast.When_Stmt: // names in the other branch aren't exported
				find(p, file, {s.body}, name, found)
				if s.else_stmt != nil {
					find(p, file, {s.else_stmt}, name, found)
				}
			case ^ast.Block_Stmt:
				find(p, file, s.stmts, name, found)
			case ^ast.Value_Decl:
				for expr in s.names {
					ident := expr.derived_expr.(^ast.Ident) or_continue
					index := find_entity(p, file, ident.pos.offset, is_definition = true) if ident.name == name else -1
					if index >= 0 && p.semantics.entities[index].kind == .Constant && p.semantics.entities[index].type >= 0 {
						append(found, index)
					}
				}
			}
		}
	}
	found: [dynamic]int // constants private to files can have the same name
	for path in p.exported {
		if file := load_file(p, path); file != nil {
			find(p, file, file.decls[:], name, &found)
		}
	}
	return found[0] if len(found) == 1 else -1, len(found) > 1
}

// Returns -1 when the identifier isn't exported or refers to several entities.
find_entity :: proc(p: ^Program, file: ^ast.File, offset: int, is_definition := false) -> int {
	exported := p.exported[file.fullpath]
	if exported == nil {
		return -1
	}
	idents := tool_format.find_idents(exported.definitions if is_definition else exported.uses, offset)
	return int(idents[0].entity) if len(idents) == 1 else -1
}

// What stands before the parentheses, it can also be a type or a builtin procedure. `entity` is -1 when it isn't known.
called_entity :: proc(p: ^Program, file: ^ast.File, call: ^ast.Call_Expr) -> (entity: int, name: string) {
	callee := ast.unparen_expr(call.expr)
	ident, _ := callee.derived_expr.(^ast.Ident)
	if selector, is_selector := callee.derived_expr.(^ast.Selector_Expr); is_selector {
		if base, is_ident := selector.expr.derived_expr.(^ast.Ident); is_ident {
			index := find_entity(p, file, base.pos.offset)
			if index >= 0 && p.semantics.entities[index].kind == .Import {
				ident = selector.field
			}
		}
	}
	return find_entity(p, file, ident.pos.offset) if ident != nil else -1, ident.name if ident != nil else ""
}

// Evaluates a constant expression with type `bool`. Names can be shadowed, even `false`, so only their entities are trusted.
evaluate_flag :: proc(p: ^Program, file: ^ast.File, expr: ^ast.Expr) -> (value, is_known: bool) {
	#partial switch e in expr.derived_expr {
	case ^ast.Paren_Expr:
		return evaluate_flag(p, file, e.expr)
	case ^ast.Unary_Expr:
		value = evaluate_flag(p, file, e.expr) or_return
		return !value, e.op.kind == .Not
	case ^ast.Binary_Expr:
		left := evaluate_flag(p, file, e.left) or_return
		right := evaluate_flag(p, file, e.right) or_return
		#partial switch e.op.kind {
		case .Cmp_And:
			return left && right, true
		case .Cmp_Or:
			return left || right, true
		}
	case ^ast.Selector_Expr:
		if e.field != nil {
			return evaluate_flag(p, file, e.field)
		}
	case ^ast.Ident:
		if index := find_entity(p, file, e.pos.offset); index >= 0 {
			entity := &p.semantics.entities[index]
			is_known = entity.kind == .Constant && (entity.value == "true" || entity.value == "false")
			return entity.value == "true", is_known
		}
		// Libraries distributed with Odin aren't exported, but they don't shadow these names.
		if p.exported[file.fullpath] == nil && library_directory(p, file.fullpath) != "" {
			switch e.name {
			case "ODIN_DISABLE_ASSERT":
				return slice.contains(p.flags, "-disable-assert"), true
			case "ODIN_NO_BOUNDS_CHECK": // `check` refuses the flag
				return false, true
			}
		}
	}
	return false, false
}

// Returns the procedure called through an identifier, nil when it can't be called. Reports why.
find_callee :: proc(p: ^Program, entity_index: int, pos: tokenizer.Pos) -> ^Procedure {
	callee, found := p.callees[entity_index]
	entity := &p.semantics.entities[entity_index]
	path := p.semantics.files[entity.file] if entity.file >= 0 else ""
	library := library_directory(p, path)
	name := entity.name if library == "" else strings.concatenate({entity.pkg, ".", entity.name})
	if callee != nil {
		name = callee.name
	}
	for attribute in entity.attributes {
		is_guard := entity.pkg == "runtime" && entity.name == "DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD"
		if strings.has_prefix(attribute.name, "deferred_") && !is_guard {
			report(p, .Error, pos, "calling `%s` with attribute `%s` isn't supported yet", name, attribute.name)
			return nil
		}
		if attribute.name != "disabled" {
			continue
		}
		is_disabled, is_known: bool
		file := load_file(p, path) if path != "" else nil
		if declaration := find_declaration(file, entity.offset) if file != nil else {}; declaration.value != nil {
			for group in declaration.decl.attributes {
				for elem in group.elems {
					value := elem.derived_expr.(^ast.Field_Value) or_continue
					if ident, is_ident := value.field.derived_expr.(^ast.Ident); is_ident && ident.name == "disabled" {
						is_disabled, is_known = evaluate_flag(p, file, value.value)
					}
				}
			}
		}
		if !is_known {
			report(p, .Error, pos, "the value of `@(disabled=%s)` of `%s` isn't known, a constant must be used instead",
			       attribute.value, name)
			return nil
		}
		if is_disabled {
			report(p, .Error, pos, "calling `%s` isn't supported yet, `@(disabled=%s)` removes the call", name, attribute.value)
			return nil
		}
	}
	if !found {
		file := load_file(p, path) if path != "" else nil
		if declaration := find_declaration(file, entity.offset) if file != nil else {}; declaration.value != nil {
			if lit, is_lit := declaration.value.derived_expr.(^ast.Proc_Lit); is_lit {
				callee, _ = make_procedure(p, entity.name, entity_index, file, lit)
			}
		}
		if callee == nil {
			report(p, .Error, pos, "the declaration of `%s` isn't supported yet", entity.name)
			return nil
		}
		if callee.builtin == .Pop && slice.contains(p.flags, "-disable-assert") {
			report(p, .Error, pos, "`%s` can't be used with `-disable-assert`, because the program wouldn't check that the array isn't empty",
			       entity.name)
			return nil
		}

		if callee.builtin == .None && library != "" {
			proofs, is_loaded := p.library_proofs[library]
			if !is_loaded {
				proofs = new(Proofs)
				p.library_proofs[library] = proofs
				for known in LIBRARY_PROOFS {
					if known.directory == library {
						parse_proofs(p, proofs, strings.concatenate({"contracts/", library, ".proof"}), known.text)
					}
				}
				file_name := strings.concatenate({p.contracts, "/", library, ".proof"})
				if p.contracts != "" && os.exists(file_name) {
					if full_name, err := os.get_absolute_path(file_name, context.allocator); err == nil {
						file_name = full_name
					}
					text, err := os.read_entire_file(file_name, context.allocator)
					if err != nil {
						report(p, .Error, {file = file_name, line = 1, column = 1}, "the file can't be read: %v", err)
					}
					parse_proofs(p, proofs, file_name, string(text)) // it refuses procedures which already have a contract
				}
				for _, predicate in proofs.predicates {
					report(p, .Error, predicate.pos, "predicates can't be used for libraries yet")
				}
				clear(&proofs.predicates)
				for _, proof in proofs.procs {
					if !proof.trusted || len(proof.loops) > 0 {
						report(p, .Error, proof.pos, "only `trusted proc` without invariants can be used for libraries")
					}
				}
			}
			callee.proof = proofs.procs[entity.name]
			if callee.proof != nil {
				if callee.instance = p.instances[entity_index]; callee.instance != nil { // types are different in each of them
					callee.proof = clone_proof(callee.proof)
				}
				caller := p.instance
				p.instance = callee.instance
				ok := bind_contracts(p, callee, proofs)
				p.instance = caller
				if !ok {
					p.callees[entity_index] = nil // errors are reported only once
					return nil
				}
				callee.name = strings.concatenate({entity.pkg, ".", entity.name})
				is_known := false
				for _, other in p.callees {
					is_known ||= other != nil && other.instance != nil && other.name == callee.name
				}
				if !is_known {
					report(p, .Unproved, pos, "the contract of `%s` is trusted", callee.name)
				}
			}
		}
		p.callees[entity_index] = callee
	}

	if callee == nil {
		return nil
	}
	is_unknown_use := callee.builtin == .None && is_generic(callee.lit) && entity_index not_in p.instances
	if callee.builtin == .None && callee.proof == nil && !(is_unknown_use && library == "") {
		if entity.file >= 0 && p.semantics.files[entity.file] in p.exported {
			report(p, .Error, pos, "`%s` has no contract, `proc %s:` is missing", callee.name, callee.name)
		} else if library != "" {
			report(p, .Error, pos, "`%s.%s` has no contract, `trusted proc %s:` is missing in `%s.proof` in the directory given by `-contracts`",
			       entity.pkg, entity.name, entity.name, library)
		} else {
			report(p, .Error, pos, "`%s.%s` has no contract, only packages distributed with Odin can have them yet",
			       entity.pkg, entity.name)
		}
		return nil
	}
	if is_unknown_use {
		report(p, .Error, pos, "this use of generic `%s` isn't supported yet", callee.name)
		return nil
	}
	return callee
}

// Finds global variables which are assigned or whose address is used anywhere in the package, even in procedures which
// aren't verified. All files must be loaded.
find_changed_globals :: proc(p: ^Program) {
	Finder :: struct {
		p:    ^Program,
		file: ^ast.File,
	}
	// Whether fields or elements of the expression are in another memory.
	is_indirect :: proc(f: ^Finder, expr: ^ast.Expr) -> bool {
		ident, _ := ast.unparen_expr(expr).derived_expr.(^ast.Ident)
		if selector, is_selector := ast.unparen_expr(expr).derived_expr.(^ast.Selector_Expr); is_selector {
			ident = selector.field
		}
		entity := find_entity(f.p, f.file, ident.pos.offset) if ident != nil else -1
		if entity < 0 || f.p.semantics.entities[entity].type < 0 {
			return false
		}
		_, kind := resolve_type(f.p, f.p.semantics.types[f.p.semantics.entities[entity].type])
		return kind == .Pointer || kind == .Slice || kind == .Dynamic
	}
	// `place` is assigned or its address is used.
	add_place :: proc(f: ^Finder, place: ^ast.Expr) {
		#partial switch e in place.derived_expr {
		case ^ast.Ident:
			if entity := find_entity(f.p, f.file, e.pos.offset); entity in f.p.globals {
				f.p.changed_globals[entity] = {}
			}
		case ^ast.Paren_Expr:
			add_place(f, e.expr)
		case ^ast.Selector_Expr:
			if !is_indirect(f, e.expr) {
				add_place(f, e.expr)
			}
		case ^ast.Index_Expr:
			if !is_indirect(f, e.expr) {
				add_place(f, e.expr)
			}
		case ^ast.Slice_Expr:
			if !is_indirect(f, e.expr) {
				add_place(f, e.expr)
			}
		case ^ast.Deref_Expr, ^ast.Call_Expr, ^ast.Comp_Lit:
		case: // it isn't understood, so everything mentioned there may change
			visitor := ast.Visitor {
				visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
					if node == nil {
						return nil
					}
					if ident, is_ident := node.derived.(^ast.Ident); is_ident {
						add_place((^Finder)(v.data), ident)
					}
					return v
				},
				data = f,
			}
			ast.walk(&visitor, place)
		}
	}

	for path in p.exported {
		finder := Finder{p, load_file(p, path)}
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				f := (^Finder)(v.data)
				#partial switch n in node.derived {
				case ^ast.Assign_Stmt:
					for lhs in n.lhs {
						add_place(f, lhs)
					}
				case ^ast.Unary_Expr:
					if n.op.kind == .And {
						add_place(f, n.expr)
					}
				case ^ast.Slice_Expr: // of an array, it points to the variable
					add_place(f, n)
				case ^ast.Selector_Call_Expr: // `x->f()` can pass the address of `x`
					add_place(f, n.expr)
				case ^ast.Using_Stmt:
					for expr in n.list {
						add_place(f, expr)
					}
				case ^ast.Range_Stmt: // `for &x in xs`
					for val in n.vals {
						if _, is_address := val.derived_expr.(^ast.Unary_Expr); is_address && !is_indirect(f, n.expr) {
							add_place(f, n.expr)
						}
					}
				case ^ast.Type_Switch_Stmt: // `switch &x in y`
					if tag, is_assign := n.tag.derived_stmt.(^ast.Assign_Stmt); is_assign {
						for rhs in tag.rhs {
							add_place(f, rhs)
						}
					}
				}
				return v
			},
			data = &finder,
		}
		for decl in finder.file.decls {
			ast.walk(&visitor, decl)
		}
	}
}

// `entity` is set for constants. The default value is in `file`, which can be from another package.
default_kind :: proc(p: ^Program, file: ^ast.File, variable: Variable) -> (kind: Default_Kind, entity: int) {
	entity = -1
	expr := ast.unparen_expr(variable.default)
	#partial switch e in expr.derived_expr {
	case ^ast.Basic_Directive:
		return .Static, -1
	case ^ast.Call_Expr:
		if _, is_directive := e.expr.derived_expr.(^ast.Basic_Directive); is_directive {
			return .Static, -1
		}
	case ^ast.Basic_Lit:
		return .Literal, -1
	case ^ast.Comp_Lit:
		if len(e.elems) == 0 {
			return .Zero, -1
		}
	case ^ast.Selector_Expr:
		if base, is_implicit := e.expr.derived_expr.(^ast.Implicit); is_implicit && base.tok.kind == .Context {
			return .Context if context_param(expr) >= 0 else .Unsupported, -1
		}
		entity = find_entity(p, file, e.field.pos.offset)
	case ^ast.Implicit_Selector_Expr:
		entity = find_entity(p, file, e.field.pos.offset)
	case ^ast.Ident:
		if e.name == "nil" || e.name == "false" {
			return .Zero, -1
		}
		entity = find_entity(p, file, e.pos.offset)
	}
	if entity >= 0 && p.semantics.entities[entity].kind == .Constant {
		return .Constant, entity
	}
	return .Unknown if is_plain(p, variable.type) else .Unsupported, -1
}

NUMBER_KINDS :: bit_set[Type_Kind]{.Boolean, .Number, .Enum}
COMPARABLE_KINDS :: bit_set[Type_Kind]{.Nil, .Boolean, .Number, .Enum, .String, .Pointer, .Slice, .Dynamic, .Allocator}

// Where an element of a literal belongs. Returns false when it isn't a direct field of the structure. `part_type` is
// empty when it isn't exported.
literal_part :: proc(
	p: ^Program, file: ^ast.File, type: string, elem: ^ast.Expr, order: int,
) -> (index: int, part_type: string, value: ^ast.Expr, ok: bool) {
	named, is_named := elem.derived_expr.(^ast.Field_Value)
	value = named.value if is_named else elem
	if _, kind := resolve_type(p, type); kind == .Array || kind == .Dynamic {
		return -1, element_type(p, type), value, true
	}
	fields := struct_fields(p, type)
	if !is_named {
		if order >= len(fields) {
			return
		}
		return order, fields[order].type, value, true
	}
	ident := named.field.derived_expr.(^ast.Ident) or_return
	for field, i in fields {
		if field.name != ident.name {
			continue
		}
		entity := find_entity(p, file, ident.pos.offset)
		if field.type == "" && !strings.contains(type, "(") && entity >= 0 && p.semantics.entities[entity].type >= 0 {
			return i, p.semantics.types[p.semantics.entities[entity].type], value, true
		}
		return i, field.type, value, true
	}
	return
}

// Returns nil when the argument isn't a slice literal without a type.
slice_literal :: proc(p: ^Program, arg: ^ast.Expr, param_type: string) -> ^ast.Comp_Lit {
	literal, is_literal := arg.derived_expr.(^ast.Comp_Lit)
	if _, kind := resolve_type(p, param_type); !is_literal || kind != .Slice {
		return nil
	}
	if literal.type != nil {
		array, is_array := literal.type.derived_expr.(^ast.Array_Type)
		if !is_array || array.len != nil || array.tag != nil {
			return nil
		}
	}
	return literal
}

// Types of all values of the expression, a call can have several of them or none. It must be bound.
value_types :: proc(procedure: ^Procedure, expr: ^ast.Expr) -> []string {
	#partial switch e in ast.unparen_expr(expr).derived_expr {
	case ^ast.Call_Expr:
		call, is_call := procedure.calls[e]
		if !is_call {
			break
		}
		types := make([]string, len(call.callee.results))
		for &type, i in types {
			type = procedure.types[e] if i == 0 else call.callee.results[i].type
		}
		return types
	case ^ast.Or_Return_Expr:
		types := value_types(procedure, e.expr)
		return types[:max(len(types) - 1, 0)]
	case ^ast.Or_Branch_Expr:
		types := value_types(procedure, e.expr)
		return types[:max(len(types) - 1, 0)]
	}
	return slice.clone([]string{procedure.types[expr]})
}

// Whether `for x in expr` evaluates the expression before each iteration and the last value decides if there is one.
// Otherwise it goes through its elements. The last value isn't always a boolean, when its type isn't known.
is_iterator :: proc(p: ^Program, procedure: ^Procedure, expr: ^ast.Expr) -> bool {
	types := value_types(procedure, expr)
	if len(types) < 2 {
		return false
	}
	_, kind := resolve_type(p, types[len(types) - 1])
	return kind != .Enum // `#optional_allocator_error`, only the first value is used
}

// The type of an expression whose value is one of two operands.
common_type :: proc(a, b: string) -> string {
	if !strings.has_prefix(a, "untyped ") || b == "untyped nil" {
		return a
	}
	return b if !strings.has_prefix(b, "untyped ") || b == "untyped float" else a
}

// Bounds of a range in `case` or `for`.
range_bounds :: proc(expr: ^ast.Expr) -> (low, high: ^ast.Expr, includes_high, ok: bool) {
	binary := ast.unparen_expr(expr).derived_expr.(^ast.Binary_Expr) or_return
	#partial switch binary.op.kind {
	case .Range_Half, .Range_Full, .Ellipsis:
		return binary.left, binary.right, binary.op.kind != .Range_Half, true
	}
	return
}

// Binds the body: finds types and callees of its expressions, binds invariants and refuses unsupported code.
bind_proc :: proc(p: ^Program, procedure: ^Procedure, proofs: ^Proofs) {
	Binder :: struct {
		p:         ^Program,
		procedure: ^Procedure,
		proofs:    ^Proofs,
		locals:    [dynamic]Variable,
		in_header: bool, // of a loop or in `case`
		in_defer:  bool,
		in_block:  bool, // the next statement is directly in a block or in `case`
		guard:     ^ast.Expr, // only here `DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD` can be called
	}

	reject :: proc(b: ^Binder, node: ^ast.Node, what: string) {
		b.procedure.failed = true
		text := source_text(b.p, b.procedure.file, node.pos.offset, node.end.offset)
		first_line := text
		if i := strings.index_any(text, "\r\n"); i >= 0 {
			first_line = strings.concatenate({strings.trim_space(text[:i]), " ..."})
		}
		report(b.p, .Error, node.pos, "%s: `%s`", what, first_line)
	}

	// Returns the type of elements of a slice, a string, an array or a pointer to one of them, empty after an error.
	bind_elements :: proc(b: ^Binder, node: ^ast.Node, type: string) -> string {
		if type == "" {
			return ""
		}
		element := element_type(b.p, indexed_type(b.p, type))
		if element == "" {
			reject(b, node, fmt.aprintf("elements of type `%s` aren't supported yet", type))
			return ""
		}
		if !has_size(b.p, element) { // they could be outside of any memory
			reject(b, node, fmt.aprintf("elements with type `%s` aren't supported yet", element))
			return ""
		}
		return element
	}

	// Rejects `(a if c else b).field` when it's an array or a dynamic array. The compiler doesn't copy it, so it could change
	// before its elements are read.
	check_array_operand :: proc(b: ^Binder, expr: ^ast.Expr) -> bool {
		if _, kind := resolve_type(b.p, b.procedure.types[expr]); kind != .Array && kind != .Dynamic {
			return true
		}
		operand := ast.unparen_expr(expr)
		for {
			#partial switch e in operand.derived_expr {
			case ^ast.Ternary_If_Expr:
				reject(b, expr, "elements of a conditional expression aren't supported yet")
				return false
			case ^ast.Selector_Expr:
				if pointed_type(b.p, b.procedure.types[e.expr]) != "" {
					return true
				}
				operand = ast.unparen_expr(e.expr)
			case: // `[i]` was already checked
				return true
			}
		}
	}

	bind_index :: proc(b: ^Binder, expr: ^ast.Expr) -> bool {
		if expr == nil {
			return true
		}
		type := bind_expr(b, expr)
		if _, kind := resolve_type(b.p, type); type != "" && kind != .Number {
			reject(b, expr, fmt.aprintf("index of type `%s` isn't supported yet", type))
			return false
		}
		return type != ""
	}

	// The address of the expression is used. The type is its own, returns false after an error.
	bind_address :: proc(b: ^Binder, node: ^ast.Node, expr: ^ast.Expr, type: string) -> bool {
		p := b.p
		operand := ast.unparen_expr(expr)
		root := operand
		find_root: for {
			#partial switch r in root.derived_expr {
			case ^ast.Selector_Expr:
				if pointed_type(p, b.procedure.types[r.expr]) != "" {
					break find_root
				}
				root = ast.unparen_expr(r.expr)
			case ^ast.Index_Expr:
				if _, kind := resolve_type(p, b.procedure.types[r.expr]); kind != .Array {
					break find_root
				}
				root = ast.unparen_expr(r.expr)
			case:
				break find_root
			}
		}
		variable := -1
		#partial switch r in root.derived_expr {
		case ^ast.Ident:
			variable = find_entity(p, b.procedure.file, r.pos.offset)
		case ^ast.Selector_Expr, ^ast.Deref_Expr, ^ast.Index_Expr:
		case:
			reject(b, node, "this address isn't supported yet")
			return false
		}
		if (root != operand || variable not_in p.globals) && !has_size(p, type) {
			// Different variables or fields could have the same address.
			reject(b, node, fmt.aprintf("address of a value with type `%s` isn't supported yet", type))
			return false
		}
		if variable >= 0 && variable not_in p.globals && !slice.contains(b.procedure.references[:], variable) {
			append(&b.procedure.pointed, variable)
		}
		return true
	}

	// Returns `type`, empty after an error.
	bind_cast :: proc(b: ^Binder, node: ^ast.Node, operand: ^ast.Expr, type: string, is_transmute := false) -> string {
		from := bind_expr(b, operand)
		if from == "" {
			return ""
		}
		_, from_kind := resolve_type(b.p, from)
		_, kind := resolve_type(b.p, type)
		if kind == .String { // the result uses the same memory
			element, _ := resolve_type(b.p, element_type(b.p, from))
			if from_kind == .String || from_kind == .Slice && element == "u8" {
				return type
			}
		}
		// `transmute` can make a boolean which is neither `true` nor `false`.
		if from_kind not_in NUMBER_KINDS || kind not_in NUMBER_KINDS || is_transmute && kind == .Boolean {
			reject(b, node, fmt.aprintf("conversion from type `%s` to `%s` isn't supported yet", from, type if type != "" else "?"))
			return ""
		}
		return type
	}

	// Returns an empty type after an error. Literals without a type have the `expected` one.
	bind_expr :: proc(b: ^Binder, expr: ^ast.Expr, expected := "") -> string {
		type := bind_expr_type(b, expr, expected)
		if is_qualified(type) {
			reject(b, expr, fmt.aprintf("type `%s` can't be told apart from another one with the same name", type))
			type = ""
		}
		b.procedure.types[expr] = type
		return type
	}

	// Results of calls are spread the same way as in `eval_list`.
	bind_list :: proc(b: ^Binder, exprs: []^ast.Expr, expected: []string) {
		i := 0
		for expr in exprs {
			bind_expr(b, expr, expected[i] if i < len(expected) else "")
			i += 1 if len(exprs) == len(expected) else len(value_types(b.procedure, expr))
		}
	}

	// Binds `or_return`, `or_break` or `or_continue`. The last value of `operand` decides, the others are the result.
	bind_exit :: proc(b: ^Binder, expr, operand: ^ast.Expr) -> string {
		type := bind_expr(b, operand)
		if type == "" {
			return ""
		}
		types := value_types(b.procedure, operand)
		last_type := types[len(types) - 1] if len(types) > 0 else ""
		if _, kind := resolve_type(b.p, last_type); kind != .Boolean && kind != .Enum && kind != .Pointer {
			reject(b, expr, fmt.aprintf("deciding by a value of type `%s` isn't supported yet", last_type))
			return ""
		}
		return type if len(types) > 1 else "()"
	}

	// Elements which aren't zeroed must not contain pointers. A boolean could be neither `true` nor `false`.
	check_garbage :: proc(b: ^Binder, call: ^ast.Call_Expr, callee: ^Procedure, element: string) -> bool {
		contains_boolean :: proc(p: ^Program, type: string) -> bool {
			_, kind := resolve_type(p, type)
			if kind == .Array {
				return contains_boolean(p, element_type(p, type))
			}
			for field in struct_fields(p, type) {
				if contains_boolean(p, field.type) {
					return true
				}
			}
			return kind == .Boolean
		}
		if !callee.keeps_garbage || is_plain(b.p, element) && !contains_boolean(b.p, element) {
			return true
		}
		reject(b, call, fmt.aprintf("elements of type `%s` which aren't zeroed aren't supported", element))
		return false
	}

	// Binds arguments of a procedure from `ARRAY_BUILTINS` and returns the type of the call, empty after an error.
	bind_array_call :: proc(b: ^Binder, call: ^ast.Call_Expr, callee: ^Procedure) -> string {
		p := b.p
		pointer := ast.unparen_expr(call.args[0])
		type := ""
		if unary, is_unary := pointer.derived_expr.(^ast.Unary_Expr); is_unary { // it doesn't use the address otherwise
			#partial switch _ in ast.unparen_expr(unary.expr).derived_expr {
			case ^ast.Ident, ^ast.Selector_Expr, ^ast.Index_Expr, ^ast.Deref_Expr:
				type = bind_expr(b, unary.expr)
			case:
				reject(b, pointer, "this address isn't supported yet")
			}
			b.procedure.types[pointer] = strings.concatenate({"^", type})
			b.procedure.types[call.args[0]] = b.procedure.types[pointer]
		} else {
			type = pointed_type(p, bind_expr(b, pointer))
			b.procedure.types[call.args[0]] = b.procedure.types[pointer]
		}
		if type == "" {
			return ""
		}
		element := bind_elements(b, call.args[0], type)
		if element == "" {
			return ""
		}
		if is_qualified(element) {
			reject(b, call, fmt.aprintf("type `%s` can't be told apart from another one with the same name", element))
			return ""
		}
		if !check_garbage(b, call, callee, element) {
			return ""
		}
		is_valid := true
		for arg, i in call.args[1:] {
			if _, is_named := arg.derived_expr.(^ast.Field_Value); is_named {
				reject(b, arg, "argument isn't supported yet")
				return ""
			}
			if callee.builtin != .Append && (i == 0 || callee.builtin != .Inject && callee.builtin != .Assign) {
				is_valid &&= bind_index(b, arg)
				continue
			}
			is_spread := call.ellipsis.kind == .Ellipsis
			arg_type := bind_expr(b, arg, strings.concatenate({"[]", element}) if is_spread else element)
			_, kind := resolve_type(p, arg_type)
			is_spread &&= kind != .String && !(kind == .Slice && is_same_type(p, element_type(p, arg_type), element))
			if arg_type != "" && is_spread {
				reject(b, arg, fmt.aprintf("appending `%s` to `%s` isn't supported yet", arg_type, type))
			}
			is_valid &&= arg_type != "" && !is_spread
		}
		if !is_valid {
			return ""
		}
		if callee.builtin == .Pop || callee.builtin == .Pop_Safe {
			return element
		}
		return callee.results[0].type if len(callee.results) > 0 else "()"
	}

	bind_expr_type :: proc(b: ^Binder, expr: ^ast.Expr, expected: string) -> string {
		UNSUPPORTED :: "expression isn't supported yet"
		p := b.p
		file := b.procedure.file
		#partial switch e in expr.derived_expr {
		case ^ast.Proc_Lit:
			b.procedure.failed = true // already reported by `check`
			return ""

		case ^ast.Paren_Expr:
			return bind_expr(b, e.expr, expected)

		case ^ast.Ident:
			index := find_entity(p, file, e.pos.offset)
			if index < 0 {
				reject(b, e, "identifier isn't understood")
				return ""
			}
			entity := &p.semantics.entities[index]
			type := p.semantics.types[entity.type] if entity.type >= 0 else ""
			#partial switch entity.kind {
			case .Constant, .Nil:
				if type == "" {
					reject(b, e, UNSUPPORTED)
				}
				return type
			case .Parameter, .Variable:
				lit := b.procedure.lit
				is_local := entity.file >= 0 && p.semantics.files[entity.file] == file.fullpath &&
				            lit.pos.offset <= entity.offset && entity.offset < lit.end.offset
				if !is_local && index not_in p.globals {
					reject(b, e, "this global variable isn't supported yet")
					return ""
				}
				return type
			}
			reject(b, e, UNSUPPORTED)
			return ""

		case ^ast.Basic_Lit:
			#partial switch e.tok.kind {
			case .Integer:
				return "untyped integer"
			case .Float:
				return "untyped float"
			case .Rune:
				return "untyped rune"
			case .String:
				return "untyped string"
			}
			reject(b, e, UNSUPPORTED)
			return ""

		case ^ast.Selector_Expr:
			if param := context_param(e); param >= 0 {
				for other in b.procedure.params {
					if other.name == CONTEXT_PARAMS[param] {
						return other.type
					}
				}
			}
			index := find_entity(p, file, e.field.pos.offset)
			if index < 0 || e.op.kind != .Period {
				reject(b, e, UNSUPPORTED)
				return ""
			}
			entity := &p.semantics.entities[index]
			type := p.semantics.types[entity.type] if entity.type >= 0 else ""
			if ident, is_ident := e.expr.derived_expr.(^ast.Ident); is_ident {
				if base := find_entity(p, file, ident.pos.offset); base >= 0 && p.semantics.entities[base].kind == .Import {
					if entity.kind != .Constant || type == "" {
						reject(b, e, UNSUPPORTED)
						return ""
					}
					return type
				}
			}
			type_ident, _ := e.expr.derived_expr.(^ast.Ident)
			if selector, is_selector := e.expr.derived_expr.(^ast.Selector_Expr); is_selector {
				type_ident = selector.field
			}
			if type_ident != nil && entity.kind == .Constant {
				if base := find_entity(p, file, type_ident.pos.offset); base >= 0 && p.semantics.entities[base].kind == .Type {
					if type == "" {
						reject(b, e, UNSUPPORTED)
					}
					return type
				}
			}
			value_type := bind_expr(b, e.expr)
			if value_type == "" {
				return ""
			}
			defined_type, has_field := field_type(p, value_type, e.field.name)
			if strings.contains(value_type, "(") || type == "" { // fields are exported once for all versions of generic structures
				type = defined_type
			}
			if !has_field || entity.kind != .Field || type == "" {
				reject(b, e, fmt.aprintf("field of type `%s` isn't supported yet", value_type))
				return ""
			}
			return type

		case ^ast.Implicit_Selector_Expr:
			index := find_entity(p, file, e.field.pos.offset)
			if index < 0 || p.semantics.entities[index].kind != .Constant || p.semantics.entities[index].type < 0 {
				reject(b, e, UNSUPPORTED)
				return ""
			}
			return p.semantics.types[p.semantics.entities[index].type]

		case ^ast.Deref_Expr:
			type := bind_expr(b, e.expr)
			if type == "" {
				return ""
			}
			definition, kind := resolve_type(p, type)
			if kind != .Pointer {
				reject(b, e, UNSUPPORTED)
				return ""
			}
			return definition[1:]

		case ^ast.Index_Expr:
			element := bind_elements(b, e, bind_expr(b, e.expr))
			return element if element != "" && check_array_operand(b, e.expr) && bind_index(b, e.index) else ""

		case ^ast.Slice_Expr:
			type := bind_expr(b, e.expr)
			is_valid := bind_elements(b, e, type) != ""
			is_valid &= bind_index(b, e.low)
			is_valid &= bind_index(b, e.high)
			if array := array_type(p, type); is_valid && array != "" {
				if pointed_type(p, type) == "" && !bind_address(b, e, e.expr, type) {
					return ""
				}
				return strings.concatenate({"[]", element_type(p, array)})
			}
			sliced := indexed_type(p, type)
			if _, kind := resolve_type(p, sliced); is_valid && kind == .Dynamic {
				return strings.concatenate({"[]", element_type(p, sliced)}) if check_array_operand(b, e.expr) else ""
			}
			return "" if !is_valid else "string" if type == "untyped string" else sliced

		case ^ast.Comp_Lit:
			type := expected
			array: ^ast.Array_Type
			if e.type != nil {
				type = ""
				array, _ = e.type.derived_expr.(^ast.Array_Type)
			}
			is_counted := false
			if array != nil && array.len != nil {
				_, is_counted = array.len.derived_expr.(^ast.Unary_Expr) // `[?]T`
			}
			if is_counted {
				if inner := type_from_ast(b.p, b.procedure.file, array.elem); inner != "" && array.tag == nil {
					type = fmt.aprintf("[%d]%s", len(e.elems), inner)
				}
			} else if e.type != nil {
				type = type_from_ast(b.p, b.procedure.file, e.type)
			}
			_, kind := resolve_type(p, type)
			// `{}` is a zero value of any type.
			is_supported := len(e.elems) == 0 || kind == .Array || kind == .Struct || kind == .Dynamic
			if e.tag != nil || kind == .Unknown || !is_supported {
				reject(b, e, fmt.aprintf("literal of type `%s` isn't supported yet", type) if type != "" else UNSUPPORTED)
				return ""
			}
			is_valid := true
			if kind == .Dynamic && len(e.elems) > 0 {
				element := bind_elements(b, e, type)
				if is_qualified(element) {
					reject(b, e, fmt.aprintf("type `%s` can't be told apart from another one with the same name", element))
					return ""
				}
				is_valid = element != ""
			}
			for elem, i in e.elems {
				_, is_named := elem.derived_expr.(^ast.Field_Value)
				_, part_type, value, is_known := literal_part(p, file, type, elem, i)
				if !is_known || is_named && is_counted {
					reject(b, elem, fmt.aprintf("field of type `%s` isn't supported yet", type) if !is_known else UNSUPPORTED)
					return ""
				}
				is_valid &= bind_expr(b, value, part_type) != ""
			}
			return type if is_valid else ""

		case ^ast.Unary_Expr:
			#partial switch e.op.kind {
			case .And:
				type := bind_expr(b, e.expr, pointed_type(p, expected))
				if type == "" {
					return ""
				}
				operand := ast.unparen_expr(e.expr)
				if _, is_literal := operand.derived_expr.(^ast.Comp_Lit); is_literal {
					if b.in_header { // each iteration would use the same memory again
						reject(b, e, "address of a literal in a header of a loop or in `case` isn't supported yet")
						return ""
					}
					if !has_size(p, type) {
						reject(b, e, fmt.aprintf("address of a value with type `%s` isn't supported yet", type))
						return ""
					}
					return strings.concatenate({"^", type})
				}
				if _, is_deref := operand.derived_expr.(^ast.Deref_Expr); is_deref {
					return strings.concatenate({"^", type})
				}
				if !bind_address(b, e, operand, type) {
					return ""
				}
				return strings.concatenate({"^", type})
			case .Add, .Sub, .Not, .Xor:
				type := bind_expr(b, e.expr)
				if type == "" {
					return ""
				}
				_, kind := resolve_type(p, type)
				if kind == .Number || kind == .Boolean || kind == .Array && e.op.kind != .Not && is_plain(p, type) {
					return type
				}
			}
			reject(b, e, UNSUPPORTED)
			return ""

		case ^ast.Binary_Expr:
			is_comparison := false
			#partial switch e.op.kind {
			case .Cmp_Eq, .Not_Eq, .Lt, .Gt, .Lt_Eq, .Gt_Eq:
				is_comparison = true
			case .Add, .Sub, .Mul, .Quo, .Mod, .Mod_Mod, .And, .Or, .Xor, .And_Not, .Shl, .Shr, .Cmp_And, .Cmp_Or:
			case:
				reject(b, e, UNSUPPORTED)
				return ""
			}
			left, right: string
			if _, is_literal := ast.unparen_expr(e.left).derived_expr.(^ast.Comp_Lit); is_literal {
				right = bind_expr(b, e.right)
				left = bind_expr(b, e.left, right)
			} else {
				left = bind_expr(b, e.left)
				right = bind_expr(b, e.right, left)
			}
			if left == "" || right == "" {
				return ""
			}
			_, left_kind := resolve_type(p, left)
			_, right_kind := resolve_type(p, right)
			are_arrays_plain := (left_kind != .Array || is_plain(p, left)) && (right_kind != .Array || is_plain(p, right))
			for kind in ([]Type_Kind{left_kind, right_kind}) {
				if kind == .Array && are_arrays_plain {
					continue
				}
				if kind != .Number && kind != .Boolean && !(is_comparison && kind in COMPARABLE_KINDS) {
					reject(b, e, fmt.aprintf("operation on types `%s` and `%s` isn't supported yet", left, right))
					return ""
				}
			}
			if is_comparison {
				return "bool"
			}
			if left_kind == .Array || right_kind == .Array { // the operation is done for each element
				return left if left_kind == .Array else right
			}
			return right if strings.has_prefix(left, "untyped ") else left

		case ^ast.Call_Expr:
			index, name := called_entity(p, file, e)
			kind := p.semantics.entities[index].kind if index >= 0 else .Invalid
			if kind == .Type && len(e.args) == 1 {
				return bind_cast(b, e, e.args[0], type_from_ast(b.p, b.procedure.file, e.expr))
			}
			if kind == .Builtin && (name == "min" || name == "max") {
				if len(e.args) == 1 { // of all values of a type
					type := type_from_ast(b.p, b.procedure.file, e.args[0])
					if _, type_kind := resolve_type(p, type); type_kind != .Number && type_kind != .Enum {
						reject(b, e, UNSUPPORTED)
						return ""
					}
					return type
				}
				result := ""
				is_valid := true
				for arg in e.args {
					type := bind_expr(b, arg)
					if _, type_kind := resolve_type(p, type); type != "" && type_kind != .Number && type_kind != .Enum {
						reject(b, e, fmt.aprintf("`%s` of type `%s` isn't supported yet", name, type))
						return ""
					}
					is_valid &&= type != ""
					result = common_type(result, type) if result != "" else type
				}
				return result if is_valid else ""
			}
			if kind == .Builtin && (name == "len" || name == "cap") && len(e.args) == 1 {
				type := bind_expr(b, e.args[0])
				_, type_kind := resolve_type(p, indexed_type(p, type))
				is_supported := type_kind == .Slice || type_kind == .String || type_kind == .Array
				if type != "" && type_kind != .Dynamic && (name == "cap" || !is_supported) {
					reject(b, e, fmt.aprintf("`%s` of type `%s` isn't supported yet", name, type))
					return ""
				}
				return "int" if type != "" else ""
			}
			can_spread := index >= 0 && p.semantics.entities[index].pkg == "runtime"
			switch name {
			case "append", "append_elems", "non_zero_append", "non_zero_append_elems", "inject_at", "inject_at_elems", "assign_at",
			     "assign_at_elems":
			case:
				can_spread = false
			}
			if kind != .Procedure {
				reject(b, e, "call isn't supported yet")
				return ""
			}
			callee := find_callee(p, index, e.pos)
			if callee == nil {
				b.procedure.failed = true
				return ""
			}
			is_spread := e.ellipsis.kind == .Ellipsis
			if is_spread && !can_spread && callee.builtin != .None {
				reject(b, e, "call isn't supported yet")
				return ""
			}

			if callee.builtin == .Temp_Guard && b.guard != expr {
				reject(b, e, "it can be called only by a separate statement in a block, not in `defer`")
				return ""
			}

			args := make([]^ast.Expr, len(callee.params))
			values: [dynamic]^ast.Expr
			if callee.builtin in ARRAY_BUILTINS {
				args = e.args
			}
			variadic: ^ast.Comp_Lit // `f(1, 2)` is the same as `f({1, 2})`
			variadic_index := -1
			for param, i in callee.params {
				if param.is_variadic && callee.builtin == .None {
					variadic_index = i
				}
			}
			for arg, i in e.args if !(callee.builtin in ARRAY_BUILTINS) else nil {
				param_index, value := i, arg
				if named, is_named := arg.derived_expr.(^ast.Field_Value); is_named {
					value = named.value
					param_index = -1
					name, _ := named.field.derived_expr.(^ast.Ident)
					for param, j in callee.params {
						if name != nil && param.name == name.name {
							param_index = j
						}
					}
				}
				if value == arg && !is_spread && variadic_index >= 0 && i >= variadic_index {
					if variadic == nil {
						variadic = ast.new(ast.Comp_Lit, value.pos, value.end)
						args[variadic_index] = variadic
						append(&values, variadic)
					}
					elems := slice.clone_to_dynamic(variadic.elems)
					append(&elems, value)
					variadic.elems, variadic.end = elems[:], value.end
					continue
				}
				if param_index < 0 || param_index >= len(args) || args[param_index] != nil {
					reject(b, arg, "argument isn't supported yet")
					return ""
				}
				args[param_index] = value
				append(&values, value)
			}
			if variadic == nil && variadic_index >= 0 && args[variadic_index] == nil {
				variadic = ast.new(ast.Comp_Lit, e.end, e.end)
				args[variadic_index] = variadic
				append(&values, variadic)
			}

			result := callee.results[0].type if len(callee.results) > 0 else "()"
			ok := true
			if callee.builtin in ARRAY_BUILTINS {
				result = bind_array_call(b, e, callee)
				ok = result != ""
			}
			for param, i in callee.params if !(callee.builtin in ARRAY_BUILTINS) else nil {
				if is_context(param) || param.is_constant && callee.builtin == .None {
					continue
				}
				arg := args[i]
				if callee.builtin == .None && strings.contains(param.type, "$") {
					reject(b, e, "call with a generic parameter isn't supported yet")
					return ""
				}
				if arg == nil && param.default != nil {
					if kind, _ := default_kind(p, callee.file, param); kind == .Unsupported {
						reject(b, e, fmt.aprintf("argument `%s` must be passed explicitly", param.name))
						ok = false
					}
					continue
				}
				if (callee.builtin == .New || callee.builtin == .Make || callee.builtin == .Make_Dynamic) && i == 0 {
					result = type_from_ast(b.p, b.procedure.file, arg)
					if result == "" {
						reject(b, arg, "allocating this type isn't supported yet")
						ok = false
					} else if callee.builtin == .New {
						result = strings.concatenate({"^", result})
					} else {
						element := bind_elements(b, arg, result)
						ok &&= element != "" && check_garbage(b, e, callee, element)
					}
					continue
				}
				if (callee.builtin == .Delete || callee.builtin == .Delete_Dynamic) && i == 0 || callee.builtin == .Copy {
					ok &&= bind_elements(b, arg, bind_expr(b, arg)) != ""
					continue
				}
				if arg == nil {
					reject(b, e, fmt.aprintf("argument `%s` isn't supported yet", param.name))
					return ""
				}
				if literal := slice_literal(p, arg, param.type); literal != nil {
					b.procedure.types[arg] = param.type
					for elem in literal.elems {
						ok &&= bind_expr(b, elem, element_type(p, param.type)) != ""
					}
					continue
				}
				ok &&= bind_expr(b, arg, param.type) != ""
			}
			for arg, i in slice.concatenate([][]^ast.Expr{args, variadic.elems if variadic != nil else nil}) {
				if arg == nil || i < len(callee.params) && callee.params[i].is_constant || len(value_types(b.procedure, arg)) < 2 {
					continue
				}
				if call, is_call := ast.unparen_expr(arg).derived_expr.(^ast.Call_Expr); is_call {
					lit := b.procedure.calls[call].callee.lit
					if (lit.tags + lit.type.tags) & {.Optional_Ok, .Optional_Allocator_Error} != {} {
						continue // only the first value is used
					}
				}
				reject(b, arg, "argument with several values isn't supported yet") // they are several arguments
				return ""
			}
			b.procedure.calls[e] = Call{callee, args, values[:]}
			return result if ok else ""

		case ^ast.Ternary_If_Expr:
			condition := bind_expr(b, e.cond)
			left := bind_expr(b, e.x, expected)
			right := bind_expr(b, e.y, expected if expected != "" else left)
			return common_type(left, right) if condition != "" && left != "" && right != "" else ""

		case ^ast.Or_Return_Expr:
			return bind_exit(b, e, e.expr)

		case ^ast.Or_Branch_Expr:
			if b.in_header {
				// In the initialization and the condition of `for` it belongs to this loop, elsewhere to the outer one.
				reject(b, e, "`or_break` or `or_continue` in a header of a loop or in `case` isn't supported yet")
				return ""
			}
			return bind_exit(b, e, e.expr)

		case ^ast.Type_Cast:
			return bind_cast(b, e, e.expr, type_from_ast(b.p, b.procedure.file, e.type), is_transmute = e.tok.kind == .Transmute)

		case ^ast.Auto_Cast:
			return bind_cast(b, e, e.expr, expected)
		}
		reject(b, expr, UNSUPPORTED)
		return ""
	}

	// `iterated` are variables of a range loop.
	// `names` say what the variables of the loop mean in invariants.
	bind_loop :: proc(b: ^Binder, stmt: ^ast.Stmt, iterated: []^ast.Expr, names := Names{}) {
		for loop in b.procedure.loops {
			if loop.stmt != stmt || loop.proof == nil {
				continue
			}
			visible := slice.clone_to_dynamic(b.locals[:])
			for expr in iterated {
				expr := expr
				if unary, is_unary := expr.derived_expr.(^ast.Unary_Expr); is_unary {
					expr = unary.expr
				}
				if ident, is_ident := expr.derived_expr.(^ast.Ident); is_ident {
					append(&visible, Variable{name = ident.name, entity = -1})
				}
			}
			names := names
			names.proofs, names.params, names.results = b.proofs, b.procedure.params, b.procedure.results
			names.has_results, names.in_loop, names.locals = true, true, visible[:]
			names.is_generic = b.procedure.instance != nil
			names.constants = b.procedure.instance.values if b.procedure.instance != nil else nil
			for invariant in loop.proof.invariants {
				if !bind_assertion(b.p, &names, invariant) || !check_live_sources(b.p, b.procedure, invariant, in_loop = true) {
					b.procedure.failed = true
				}
			}
		}
	}

	add_locals :: proc(b: ^Binder, names: []^ast.Expr) {
		for name in names {
			ident := name.derived_expr.(^ast.Ident) or_continue
			if ident.name == "_" {
				continue
			}
			index := find_entity(b.p, b.procedure.file, ident.pos.offset, is_definition = true)
			if index < 0 || b.p.semantics.entities[index].type < 0 {
				reject(b, ident, "variable isn't understood")
				continue
			}
			type := b.p.semantics.types[b.p.semantics.entities[index].type]
			append(&b.locals, Variable{name = ident.name, type = type, entity = index})
		}
	}

	// Binds statements of a block or of a `case`.
	bind_block :: proc(b: ^Binder, stmts: []^ast.Stmt) {
		// Constants, types and procedures are visible in the whole block and hide those with the same name outside of it.
		for stmt in stmts {
			if decl, is_decl := stmt.derived_stmt.(^ast.Value_Decl); is_decl && !decl.is_mutable {
				for name in decl.names {
					ident := name.derived_expr.(^ast.Ident) or_continue
					index := find_entity(b.p, b.procedure.file, ident.pos.offset, is_definition = true)
					type := b.p.semantics.entities[index].type if index >= 0 else -1
					append(&b.locals, Variable{name = ident.name, type = b.p.semantics.types[type] if type >= 0 else "", entity = index})
				}
			}
		}
		is_changed, is_deferred := false, false
		for stmt in stmts {
			b.in_block = true
			bind_stmt(b, stmt)
			#partial switch s in stmt.derived_stmt {
			case ^ast.Defer_Stmt:
				is_deferred = is_changed
			case ^ast.Assign_Stmt:
				for lhs in s.lhs {
					if context_param(lhs) < 0 {
						continue
					}
					if is_deferred {
						// The deferred statement can use the new value: https://github.com/odin-lang/Odin/issues/9021
						reject(b, lhs, "`context` can't be changed again after `defer`, it isn't obvious which one is used there")
					}
					is_changed = true
				}
			}
		}
	}

	bind_stmt :: proc(b: ^Binder, stmt: ^ast.Stmt) {
		UNSUPPORTED :: "statement isn't supported yet"
		if stmt == nil {
			return
		}
		// A deferred change can damage `context` of the code after a `return`: https://github.com/odin-lang/Odin/issues/8218
		is_in_block := b.in_block && !b.in_defer
		b.in_block = false
		visible := len(b.locals)
		#partial switch s in stmt.derived_stmt {
		case ^ast.Empty_Stmt:
			return

		case ^ast.Block_Stmt:
			if s.label != nil {
				reject(b, s, "label of a block isn't supported yet")
			}
			bind_block(b, s.stmts)
			resize(&b.locals, visible)
			return

		case ^ast.Expr_Stmt:
			#partial switch _ in s.expr.derived_expr {
			case ^ast.Call_Expr, ^ast.Or_Return_Expr, ^ast.Or_Branch_Expr:
				b.guard = s.expr if is_in_block else nil
				bind_expr(b, s.expr)
				return
			}

		case ^ast.Value_Decl:
			if !s.is_mutable {
				// Constants are evaluated by the compiler and nested procedures are verified separately.
				return
			}
			if s.is_using || len(s.attributes) > 0 {
				reject(b, s, UNSUPPORTED)
			}
			expected := make([]string, len(s.names))
			for name, i in s.names {
				index := find_entity(b.p, b.procedure.file, name.pos.offset, is_definition = true)
				if index >= 0 && b.p.semantics.entities[index].type >= 0 {
					expected[i] = b.p.semantics.types[b.p.semantics.entities[index].type]
				}
			}
			bind_list(b, s.values, expected)
			add_locals(b, s.names)
			return

		case ^ast.Assign_Stmt:
			expected := make([]string, len(s.lhs))
			for lhs, i in s.lhs {
				if ident, is_ident := lhs.derived_expr.(^ast.Ident); is_ident && ident.name == "_" {
					continue
				}
				if context_param(lhs) >= 0 && !(is_in_block && len(s.lhs) == 1) {
					reject(b, lhs, "`context` can be changed only by a separate statement in a block, not in `defer`")
					continue
				}
				type := bind_expr(b, lhs)
				expected[i] = type
				if s.op.kind != .Eq && type != "" {
					_, kind := resolve_type(b.p, type)
					if kind != .Number && kind != .Boolean && !(kind == .Array && is_plain(b.p, type)) {
						reject(b, s, UNSUPPORTED)
					}
				}
			}
			bind_list(b, s.rhs, expected)
			return

		case ^ast.If_Stmt:
			if s.label != nil {
				reject(b, s, "label of `if` isn't supported yet")
			}
			bind_stmt(b, s.init)
			bind_expr(b, s.cond)
			bind_stmt(b, s.body)
			bind_stmt(b, s.else_stmt)
			resize(&b.locals, visible)
			return

		case ^ast.Switch_Stmt:
			bind_stmt(b, s.init)
			tag_type := bind_expr(b, s.cond) if s.cond != nil else ""
			if _, kind := resolve_type(b.p, tag_type); tag_type != "" && kind not_in COMPARABLE_KINDS {
				reject(b, s, fmt.aprintf("`switch` over type `%s` isn't supported yet", tag_type))
			}
			for clause_stmt in s.body.derived_stmt.(^ast.Block_Stmt).stmts {
				clause := clause_stmt.derived_stmt.(^ast.Case_Clause)
				b.in_header = true
				for expr in clause.list {
					if low, high, _, is_range := range_bounds(expr); is_range {
						bind_expr(b, low, tag_type)
						bind_expr(b, high, tag_type)
						continue
					}
					type := bind_expr(b, expr, tag_type)
					if _, kind := resolve_type(b.p, type); type != "" && kind not_in COMPARABLE_KINDS {
						reject(b, expr, fmt.aprintf("`case` of type `%s` isn't supported yet", type))
					}
				}
				b.in_header = false
				visible_in_clause := len(b.locals)
				bind_block(b, clause.body)
				resize(&b.locals, visible_in_clause)
			}
			resize(&b.locals, visible)
			return

		case ^ast.For_Stmt:
			b.in_header = true
			bind_stmt(b, s.init)
			bind_loop(b, s, nil)
			if s.cond != nil {
				bind_expr(b, s.cond)
			}
			bind_stmt(b, s.post)
			b.in_header = false
			bind_stmt(b, s.body)
			resize(&b.locals, visible)
			return

		case ^ast.Range_Stmt:
			names := slice.clone(s.vals)
			positions: Names
			is_supported := s.init == nil && !s.reverse
			is_reference := false
			for &name, i in names {
				if unary, is_unary := name.derived_expr.(^ast.Unary_Expr); is_unary && i == 0 {
					name, is_reference = unary.expr, true
				}
				_, is_ident := name.derived_expr.(^ast.Ident)
				is_supported &&= is_ident
			}
			is_bound := false
			max_name_count := 2 // the third one is `lane` of `#unroll`
			b.in_header = true
			if low, high, _, is_interval := range_bounds(s.expr); is_interval {
				low_type, high_type := bind_expr(b, low), bind_expr(b, high)
				is_bound = low_type != "" && high_type != ""
				for type in ([]string{low_type, high_type}) {
					_, kind := resolve_type(b.p, type)
					is_supported &&= !is_bound || kind == .Number || kind == .Enum
				}
				if len(names) > 0 && is_supported {
					positions.loop_index = names[0].derived_expr.(^ast.Ident).name
					index := find_entity(b.p, b.procedure.file, names[0].pos.offset, is_definition = true)
					if index >= 0 && b.p.semantics.entities[index].type >= 0 {
						positions.loop_index_type = b.p.semantics.types[b.p.semantics.entities[index].type]
					}
				}
			} else {
				type := bind_expr(b, s.expr)
				is_bound = type != "" && check_array_operand(b, s.expr)
				_, kind := resolve_type(b.p, type)
				types: []string // of variables
				if is_bound && is_iterator(b.p, b.procedure, s.expr) {
					types = value_types(b.procedure, s.expr)
					max_name_count = len(types) - 1
					_, condition_kind := resolve_type(b.p, types[max_name_count])
					is_supported &&= condition_kind == .Boolean
				} else {
					array := array_type(b.p, type)
					is_supported &&= !is_bound || kind == .Slice || kind == .Dynamic || array != ""
					types = slice.clone([]string{element_type(b.p, array if array != "" else type)})
					if len(names) > 0 && is_supported {
						positions.loop_element = names[0].derived_expr.(^ast.Ident).name
					}
					if len(names) > 1 && is_supported {
						positions.loop_index, positions.loop_index_type = names[1].derived_expr.(^ast.Ident).name, "int"
					}
				}
				for variable_type in types {
					if is_bound && is_supported && is_qualified(variable_type) {
						reject(b, s, fmt.aprintf("type `%s` can't be told apart from another one with the same name", variable_type))
						is_bound = false
					}
				}
				if (is_reference || kind == .Dynamic) && is_supported && is_bound {
					is_bound = bind_elements(b, s, type) != ""
					if is_bound && kind == .Array {
						is_bound = bind_address(b, s, s.expr, type)
					}
				}
			}
			b.in_header = false
			for name in ([]^string{&positions.loop_index, &positions.loop_element}) {
				if name^ == "_" || is_float(b.p, positions.loop_index_type) {
					name^ = ""
				}
			}
			bind_loop(b, s, s.vals, positions)
			if !is_supported || is_bound && len(names) > max_name_count {
				reject(b, s, "only `for` through numbers, slices, arrays and iterators is supported yet")
			} else if is_bound {
				add_locals(b, names)
				index := range_variable(b.p, b.procedure.file, names[0]) if is_reference else -1
				if index >= 0 {
					append(&b.procedure.references, index)
				}
			}
			bind_stmt(b, s.body)
			resize(&b.locals, visible)
			return

		case ^ast.Defer_Stmt:
			was_in_defer := b.in_defer
			b.in_defer = true
			bind_stmt(b, s.stmt)
			b.in_defer = was_in_defer
			return

		case ^ast.Return_Stmt:
			expected := make([]string, len(b.procedure.results))
			for result, i in b.procedure.results {
				expected[i] = result.type
			}
			bind_list(b, s.results, expected)
			return

		case ^ast.Branch_Stmt:
			if s.tok.kind == .Break || s.tok.kind == .Continue || s.tok.kind == .Fallthrough {
				return
			}
		}
		reject(b, stmt, UNSUPPORTED)
	}

	lit := procedure.lit
	visitor := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			label: ^ast.Expr
			#partial switch n in node.derived {
			case ^ast.Proc_Lit:
				return nil
			case ^ast.For_Stmt:
				label = n.label
			case ^ast.Range_Stmt:
				label = n.label
			case:
				return v
			}
			loop := Loop{stmt = (^ast.Stmt)(node)}
			if label != nil {
				if ident, is_ident := label.derived_expr.(^ast.Ident); is_ident {
					loop.label = ident.name
				}
			}
			append((^[dynamic]Loop)(v.data), loop)
			return v
		},
		data = &procedure.loops,
	}
	ast.walk(&visitor, lit.body)
	slice.stable_sort_by(procedure.loops[:], proc(a, b: Loop) -> bool {return a.stmt.pos.offset < b.stmt.pos.offset})

	if procedure.proof != nil {
		for &proof in procedure.proof.loops {
			found: ^Loop
			is_ambiguous := false
			for &loop, i in procedure.loops {
				if proof.number == i + 1 || proof.label != "" && proof.label == loop.label {
					is_ambiguous ||= found != nil
					found = &loop
				}
			}
			name := proof.label if proof.label != "" else fmt.aprint(proof.number)
			switch {
			case found == nil:
				report(p, .Error, proof.pos, "loop `%s` doesn't exist, `%s` has %d loops", name, procedure.name, len(procedure.loops))
			case is_ambiguous:
				report(p, .Error, proof.pos, "several loops of `%s` have label `%s`, use a number", procedure.name, name)
			case found.proof != nil:
				report(p, .Error, proof.pos, "loop `%s` already has invariants", name)
			case:
				found.proof = &proof
				continue
			}
			procedure.failed = true
		}
	}

	b := &Binder{p = p, procedure = procedure, proofs = proofs}
	for variables in ([][]Variable{procedure.params, procedure.results}) {
		for variable in variables {
			if strings.contains(variable.type, "$") {
				b.procedure.failed = true
				report(p, .Error, lit.pos, "generic type `%s` isn't supported yet", variable.type)
				return
			}
		}
	}
	if procedure.instance != nil && procedure.instance.is_shared {
		types := slice.concatenate([][]string{procedure.instance.params, procedure.instance.results})
		for _, value in procedure.instance.values {
			types = slice.concatenate([][]string{types, {value.type}})
		}
		KEYWORDS := []string{"proc", "struct", "enum", "union", "distinct", "dynamic", "map", "matrix", "bit_set"}
		for type in types {
			for start := 0; start < len(type); {
				end := start
				for end < len(type) && is_name_byte(type[end]) {
					end += 1
				}
				name := type[start:end]
				is_field := end < len(type) && type[end] == ':'
				if name == "true" || name == "false" || name == "" || is_field || '0' <= name[0] && name[0] <= '9' || slice.contains(KEYWORDS, name) {
					start = max(end, start + 1)
					continue
				}
				if end < len(type) && type[end] == '(' { // a generic structure, its arguments are checked separately
					name = type[start:closing_bracket(type, end) + 1]
				}
				definition, is_known := p.types[name]
				if is_known && definition == "" || !is_known && !slice.contains(BASIC_TYPES, name) {
					b.procedure.failed = true
					report(p, .Error, lit.pos, "uses with type `%s` can't be told apart, several types could have this name", name)
					return
				}
				start = end
			}
		}
	}
	if .No_Bounds_Check in (lit.tags | lit.type.tags) {
		lit.body.state_flags += {.No_Bounds_Check}
	}
	for fields in ([]^ast.Field_List{lit.type.params, lit.type.results}) {
		if fields == nil {
			continue
		}
		for field in fields.list {
			if field.flags & {.Using, .C_Vararg, .By_Ptr, .Subtype} != {} {
				reject(b, field, "parameter isn't supported yet")
			}
		}
	}
	for result in procedure.results {
		if result.default == nil {
			continue
		}
		if kind, _ := default_kind(p, procedure.file, result); kind == .Unsupported {
			reject(b, result.default, "this default value of a result isn't supported yet")
		}
	}

	// Replaces `when` by statements of its chosen branch, they belong to the scope around. Loops already have their numbers,
	// so the numbers are the same in all instances.
	chosen := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			// Statements without their own `#bounds_check` or `#no_bounds_check` get `flags` of `when` around them.
			add_chosen :: proc(b: ^Binder, chosen: ^[dynamic]^ast.Stmt, stmts: []^ast.Stmt, flags: ast.Node_State_Flags) {
				generated := b.p.generated[b.procedure.file.fullpath]
				for stmt in stmts {
					if stmt.state_flags & {.Bounds_Check, .No_Bounds_Check} == {} {
						stmt.state_flags += flags
					}
					if generated != nil {
						if segment := find_segment(generated, stmt.pos.offset); segment.origin == segment.end {
							continue // added by `instantiate`
						}
					}
					when_stmt, is_when := stmt.derived_stmt.(^ast.When_Stmt)
					if !is_when {
						if expr_stmt, is_expr := stmt.derived_stmt.(^ast.Expr_Stmt); is_expr {
							if call, is_call := expr_stmt.expr.derived_expr.(^ast.Call_Expr); is_call {
								directive, is_directive := call.expr.derived_expr.(^ast.Basic_Directive)
								if is_directive && directive.name == "assert" {
									continue // the compiler checks it
								}
							}
						}
						append(chosen, stmt)
						continue
					}
					inactive := b.p.exported[b.procedure.file.fullpath].inactive
					chosen_count := 0
					for branch in ([]^ast.Stmt{when_stmt.body, when_stmt.else_stmt}) {
						is_chosen := branch != nil
						for i := 0; i < len(inactive) && is_chosen; i += 2 {
							is_chosen = int(inactive[i]) != branch.pos.offset
						}
						if !is_chosen {
							continue
						}
						chosen_count += 1
						if chosen_count > 1 { // the compiler hasn't checked it
							reject(b, when_stmt, "it isn't known which branch is used")
							continue
						}
						inner_flags := stmt.state_flags & {.Bounds_Check, .No_Bounds_Check}
						if block, is_block := branch.derived_stmt.(^ast.Block_Stmt); is_block {
							add_chosen(b, chosen, block.stmts, inner_flags)
						} else {
							add_chosen(b, chosen, {branch}, inner_flags)
						}
					}
				}
			}
			if node == nil {
				return nil
			}
			b := (^Binder)(v.data)
			#partial switch n in node.derived {
			case ^ast.Proc_Lit:
				return nil
			case ^ast.Block_Stmt:
				stmts: [dynamic]^ast.Stmt
				add_chosen(b, &stmts, n.stmts, {})
				n.stmts = stmts[:]
			case ^ast.Case_Clause:
				stmts: [dynamic]^ast.Stmt
				add_chosen(b, &stmts, n.body, {})
				n.body = stmts[:]
			}
			return v
		},
		data = b,
	}
	ast.walk(&chosen, lit.body)
	bind_stmt(b, lit.body)
}
