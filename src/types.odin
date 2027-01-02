package odin_prove

import "core:fmt"
import "core:odin/ast"
import tool_format "core:odin/tool-format"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strconv"
import "core:strings"

// Types are handled as text, the way `-export-semantics` writes them: names have no packages.

Type_Kind :: enum {
	Unknown, // the definition isn't known, is ambiguous or isn't supported
	Nil,
	Boolean,
	Number,
	Enum,
	String,
	Pointer,
	Slice,
	Dynamic, // `[dynamic]int`
	Array, // `[4]int`, also `[..]int`, see `ELEMENTS`
	Allocator,
	Struct,
}

ALLOCATOR_DEFINITION :: "struct {procedure: Allocator_Proc, data: rawptr}"
ALLOCATOR_ERROR_DEFINITION :: "enum u8 {None, Out_Of_Memory, Invalid_Pointer, Invalid_Argument, Mode_Not_Implemented}"

add_type :: proc(p: ^Program, entity_index: int) {
	entity := &p.semantics.entities[entity_index]
	if entity.kind != .Type || entity.type < 0 {
		return
	}
	if entity.file >= len(p.semantics.exported) && slice.contains(BASIC_TYPES, entity.name) {
		return // an alias like `c.int`, the export writes it as `i32`
	}
	definition := p.semantics.types[entity.type]
	if strings.has_prefix(definition, "$") || strings.contains(entity.name, "$") {
		return // `$T` or `List($T)`, types of values never mention them
	}
	is_instance := strings.contains(entity.name, "(")
	if (is_instance || definition == "struct {}") && entity.file >= 0 {
		file := load_file(p, p.semantics.files[entity.file])
		declaration := find_declaration(file, entity.offset) if file != nil else {}
		if is_instance && entity.name not_in p.type_instances {
			p.type_instances[entity.name] = declaration.value
		} else if !is_instance && declaration.value != nil && generic_struct(declaration.value) != nil {
			p.generic_types[entity.name] = {}
			return
		}
	}
	old_index, found := p.type_entities[entity.name]
	if !found {
		p.types[entity.name] = definition
		p.type_entities[entity.name] = entity_index
		return
	}
	// Definitions with the same text are interchangeable, because names in them are unique too. It's also how an alias
	// looks. When there are many fields, the text has only their number.
	old := &p.semantics.entities[old_index]
	is_same_declaration := old.file == entity.file && old.offset == entity.offset
	if p.types[entity.name] != definition || strings.has_suffix(definition, "fields...}") && !is_same_declaration {
		p.types[entity.name] = ""
	}
}

// A constant declaration, usually of a type. Basic types have no `value`, for unknown ones the `name` is empty too.
Declaration :: struct {
	file:  ^ast.File,
	name:  string,
	value: ^ast.Expr,
	decl:  ^ast.Value_Decl, // only from `find_declaration`

	// Only for a generic structure with concrete arguments.
	instance: string, // `List(int)`
	args:     map[string]string, // types and constants by names of parameters
}

// Returns nil for other types.
generic_struct :: proc(type: ^ast.Expr) -> ^ast.Struct_Type {
	struct_type, _ := type.derived_expr.(^ast.Struct_Type)
	return struct_type if struct_type != nil && struct_type.poly_params != nil else nil
}

// The export writes `List($T=int)`, here it's `List(int)`. Characters with a special meaning are escaped in string
// constants, so types can be split without looking for quotes.
shorten_type :: proc(type: string) -> string {
	if !strings.contains(type, "(") {
		return type
	}
	b := strings.builder_make()
	is_quoted := false
	for i := 0; i < len(type); i += 1 {
		c := type[i]
		if c == '"' {
			is_quoted = !is_quoted
		} else if is_quoted && !is_name_byte(c) && c != ' ' {
			fmt.sbprintf(&b, "\\%02x", c)
			if c == '\\' { // the next one isn't the end
				i += 1
				fmt.sbprintf(&b, "%02x", type[i])
			}
			continue
		} else if !is_quoted && c == '$' {
			end := i + 1
			for end < len(type) && is_name_byte(type[end]) {
				end += 1
			}
			if end < len(type) && type[end] == '=' {
				i = end
				continue
			}
		}
		strings.write_byte(&b, c)
	}
	return strings.to_string(b)
}

BASIC_TYPES := []string{
	"bool", "b8", "b16", "b32", "b64", "int", "uint", "uintptr", "rune", "i8", "i16", "i32", "i64", "i128", "u8", "u16",
	"u32", "u64", "u128", "f16", "f32", "f64", "byte", "string", "cstring", "rawptr", "typeid", "any",
}

// `offset` is the one of the declared name, at any depth.
find_declaration :: proc(file: ^ast.File, offset: int) -> (declaration: Declaration) {
	Finder :: struct {
		offset: int,
		found:  Declaration,
	}
	finder := Finder{offset, {file = file}}
	visitor := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			finder := (^Finder)(v.data)
			if node == nil || finder.found.value != nil {
				return nil
			}
			if decl, is_decl := node.derived.(^ast.Value_Decl); is_decl && len(decl.names) == len(decl.values) {
				for name, i in decl.names {
					ident, is_ident := name.derived_expr.(^ast.Ident)
					if is_ident && !decl.is_mutable && name.pos.offset == finder.offset {
						finder.found.name, finder.found.value, finder.found.decl = ident.name, decl.values[i], decl
					}
				}
			}
			return v
		},
		data = &finder,
	}
	for decl in file.decls {
		ast.walk(&visitor, decl)
	}
	return finder.found if finder.found.value != nil else {}
}

// Finds a constant or a type in the scope of the package. Files for all targets are searched, so there can be several
// declarations with the name. Then it isn't known which one is used and nothing is returned.
find_in_package :: proc(p: ^Program, directory, name: string) -> Declaration {
	add_decls :: proc(declarations: ^map[string]Declaration, file: ^ast.File, stmts: []^ast.Stmt) {
		for stmt in stmts {
			#partial switch s in stmt.derived_stmt {
			case ^ast.When_Stmt:
				add_decls(declarations, file, {s.body})
				if s.else_stmt != nil {
					add_decls(declarations, file, {s.else_stmt})
				}
			case ^ast.Block_Stmt:
				add_decls(declarations, file, s.stmts)
			case ^ast.Value_Decl:
				for name, i in s.names {
					if ident, is_ident := name.derived_expr.(^ast.Ident); is_ident {
						is_known := !s.is_mutable && len(s.names) == len(s.values) && ident.name not_in declarations
						declarations[ident.name] = {file = file, name = ident.name, value = s.values[i]} if is_known else {}
					}
				}
			}
		}
	}

	declarations, is_loaded := p.packages[directory]
	if !is_loaded {
		entries, _ := os.read_all_directory_by_path(directory, context.allocator)
		for entry in entries {
			if filepath.ext(entry.name) != ".odin" {
				continue
			}
			file := load_file(p, entry.fullpath)
			if file == nil { // anything could be declared there
				declarations = nil
				break
			}
			add_decls(&declarations, file, file.decls[:])
		}
		p.packages[directory] = declarations
	}
	return declarations[name]
}

// The directory is empty when it isn't known.
imported_directory :: proc(p: ^Program, file: ^ast.File, expr: ^ast.Expr) -> (directory: string, is_import: bool) {
	ident := expr.derived_expr.(^ast.Ident) or_return
	for decl in file.imports {
		path := strings.trim(decl.relpath.text, "\"`")
		colon := strings.index_byte(path, ':')
		name := decl.name.text if decl.name.text != "" else filepath.base(path[colon + 1:])
		if name != ident.name {
			continue
		}
		if colon < 0 {
			directory, _ = filepath.join({filepath.dir(file.fullpath), path}, context.allocator)
		} else if path[:colon] == "base" || path[:colon] == "core" || path[:colon] == "vendor" {
			directory, _ = filepath.join({p.odin_root, path[:colon], path[colon + 1:]}, context.allocator)
		}
		return directory, true
	}
	return
}

// Follows aliases. Other expressions than names are returned as they are, without a name.
find_named :: proc(p: ^Program, file: ^ast.File, expr: ^ast.Expr) -> Declaration {
	found := Declaration{file = file, value = expr}
	for _ in 0 ..< 32 {
		value := ast.unparen_expr(found.value)
		directory := filepath.dir(found.file.fullpath)
		ident, is_ident := value.derived_expr.(^ast.Ident)
		selector, is_selector := value.derived_expr.(^ast.Selector_Expr)
		if is_selector {
			is_import: bool
			ident = selector.field
			directory, is_import = imported_directory(p, found.file, selector.expr)
			if !is_import || directory == "" {
				return {}
			}
		} else if !is_ident {
			found.value = value
			return found
		}

		is_basic := slice.contains(BASIC_TYPES, ident.name)
		if exported := p.exported[found.file.fullpath]; exported != nil { // it can also be local
			index := find_entity(p, found.file, ident.pos.offset)
			for use in tool_format.find_idents(exported.uses, ident.pos.offset) if index < 0 else nil {
				if !strings.contains(p.semantics.entities[use.entity].name, "(") { // others are its instances
					index = int(use.entity)
				}
			}
			if index < 0 {
				return {}
			}
			entity := &p.semantics.entities[index]
			if entity.file < 0 {
				return {name = ident.name} if is_basic else {}
			}
			declaring_file := load_file(p, p.semantics.files[entity.file])
			found = find_declaration(declaring_file, entity.offset) if declaring_file != nil else {}
		} else if is_basic && directory == strings.concatenate({p.odin_root, "/base/builtin"}) {
			return {name = ident.name}
		} else {
			name := ident.name
			found = find_in_package(p, directory, name)
			if found.value == nil && is_ident && is_basic && name not_in p.packages[directory] {
				return {name = name}
			}
		}
		if found.value == nil {
			return {}
		}
	}
	return {}
}

// The value of an integer constant. In a declaration of a generic structure `args` are values of its parameters.
integer_constant :: proc(
	p: ^Program, file: ^ast.File, expr: ^ast.Expr, args: map[string]string = nil, depth := 16,
) -> (value: i128, ok: bool) {
	LIMIT :: 1 << 62
	if ident, is_ident := ast.unparen_expr(expr).derived_expr.(^ast.Ident); is_ident { // it can be `$N`
		if arg, is_param := args[ident.name]; is_param {
			value, ok = strconv.parse_i128(arg)
			return value, ok && -LIMIT < value && value < LIMIT
		}
		entity := find_entity(p, file, ident.pos.offset)
		if entity >= 0 && p.semantics.entities[entity].kind == .Constant {
			value, ok = strconv.parse_i128(p.semantics.entities[entity].value)
			return value, ok && -LIMIT < value && value < LIMIT
		}
	}
	found := find_named(p, file, expr)
	if found.value == nil || depth == 0 {
		return
	}
	inner_args := args if found.value == ast.unparen_expr(expr) else nil
	#partial switch e in found.value.derived_expr {
	case ^ast.Basic_Lit:
		value = strconv.parse_i128(e.tok.text) or_return
	case ^ast.Binary_Expr:
		left := integer_constant(p, found.file, e.left, inner_args, depth - 1) or_return
		right := integer_constant(p, found.file, e.right, inner_args, depth - 1) or_return
		#partial switch e.op.kind {
		case .Add:
			value = left + right
		case .Sub:
			value = left - right
		case .Mul:
			value = left * right
		case .Shl:
			if left < 0 || right < 0 || right > 62 {
				return
			}
			value = left << uint(right)
		case:
			return
		}
	case:
		return
	}
	return value, -LIMIT < value && value < LIMIT
}

// The type written the way it's exported, except that names of unexported types can be qualified, see `type_name`. It's
// empty when the type isn't known or can't be written. In a declaration of a generic structure `args` are values of its
// parameters.
type_from_ast :: proc(
	p: ^Program, file: ^ast.File, expr: ^ast.Expr, args: map[string]string = nil, depth := 16,
) -> string {
	if depth == 0 {
		return ""
	}
	if ident, is_ident := ast.unparen_expr(expr).derived_expr.(^ast.Ident); is_ident {
		if arg, is_param := args[ident.name]; is_param {
			return arg
		}
		if type, is_param := p.type_params[find_entity(p, file, ident.pos.offset)]; is_param {
			return type
		}
	}
	found := find_named(p, file, expr)
	if found.value == nil && found.name != "" {
		return "u8" if found.name == "byte" else found.name
	}
	ident, _ := ast.unparen_expr(expr).derived_expr.(^ast.Ident)
	if selector, is_selector := ast.unparen_expr(expr).derived_expr.(^ast.Selector_Expr); is_selector {
		ident = selector.field
	}
	is_declared := false
	if found.value != nil {
		#partial switch _ in found.value.derived_expr {
		case ^ast.Struct_Type, ^ast.Enum_Type, ^ast.Distinct_Type, ^ast.Union_Type, ^ast.Bit_Field_Type, ^ast.Proc_Type:
			is_declared = found.name != ""
		}
	}
	if ident != nil && !is_declared { // the declaration of `c.ulong` depends on the target
		entity := find_entity(p, file, ident.pos.offset)
		if entity >= 0 && p.semantics.entities[entity].kind == .Type && p.semantics.entities[entity].type >= 0 {
			if text := p.semantics.types[p.semantics.entities[entity].type]; slice.contains(BASIC_TYPES, text) {
				return text
			}
		}
	}
	if found.value == nil {
		return ""
	}
	inner_args := args if found.value == ast.unparen_expr(expr) else nil // declarations of aliases don't know them
	prefix: string
	elem: ^ast.Expr
	#partial switch e in found.value.derived_expr {
	case ^ast.Struct_Type:
		if e.poly_params != nil {
			return ""
		}
		return type_name(p, found) if found.name != "" else struct_definition(p, found.file, e, inner_args, depth - 1)
	case ^ast.Call_Expr:
		return instance_from_ast(p, found.file, e, inner_args, depth - 1)
	case ^ast.Enum_Type, ^ast.Distinct_Type, ^ast.Union_Type, ^ast.Bit_Field_Type, ^ast.Proc_Type:
		return type_name(p, found) if found.name != "" else ""
	case ^ast.Pointer_Type:
		if e.tag != nil {
			return ""
		}
		prefix, elem = "^", e.elem
	case ^ast.Multi_Pointer_Type:
		prefix, elem = "[^]", e.elem
	case ^ast.Dynamic_Array_Type:
		if e.tag != nil {
			return ""
		}
		prefix, elem = "[dynamic]", e.elem
	case ^ast.Array_Type:
		if e.tag != nil {
			return ""
		}
		prefix, elem = "[]", e.elem
		if e.len != nil {
			length, ok := integer_constant(p, found.file, e.len, inner_args)
			if !ok || length < 0 {
				return ""
			}
			prefix = fmt.aprintf("[%d]", length)
		}
	case:
		return ""
	}
	inner := type_from_ast(p, found.file, elem, inner_args, depth - 1)
	return strings.concatenate({prefix, inner}) if inner != "" else ""
}

// The name of a generic structure with concrete arguments, like `List(int)`. Empty when it isn't known.
instance_from_ast :: proc(
	p: ^Program, file: ^ast.File, call: ^ast.Call_Expr, outer_args: map[string]string, depth: int,
) -> string {
	callee := ast.unparen_expr(call.expr)
	ident, _ := callee.derived_expr.(^ast.Ident)
	if selector, is_selector := callee.derived_expr.(^ast.Selector_Expr); is_selector {
		ident = selector.field
	}
	if exported := p.exported[file.fullpath]; exported != nil && ident != nil {
		name := ""
		count := 0 // there can be more in a declaration of another generic structure
		for use in tool_format.find_idents(exported.uses, ident.pos.offset) {
			used := &p.semantics.entities[use.entity]
			if used.kind == .Type && strings.contains(used.name, "(") && !strings.contains(used.name, "$") {
				name = used.name
				count += 1
			}
		}
		if count == 1 {
			return name
		}
	}

	found := find_named(p, file, call.expr)
	struct_type := generic_struct(found.value) if found.value != nil && found.name != "" else nil
	if struct_type == nil {
		return ""
	}
	args: map[string]string
	texts: [dynamic]string
	index := 0
	for field in struct_type.poly_params.list {
		is_type := false
		if field.type != nil {
			_, is_type = field.type.derived_expr.(^ast.Typeid_Type)
		}
		for name in field.names {
			param := name
			if poly, is_poly := param.derived_expr.(^ast.Poly_Type); is_poly {
				param = poly.type
			}
			param_name := param.derived_expr.(^ast.Ident).name
			arg, arg_file, known := field.default_value, found.file, args
			for other, i in call.args {
				named, is_named := other.derived_expr.(^ast.Field_Value)
				if is_named {
					named_ident, _ := named.field.derived_expr.(^ast.Ident)
					if named_ident != nil && named_ident.name == param_name {
						arg, arg_file, known = named.value, file, outer_args
					}
				} else if i == index {
					arg, arg_file, known = other, file, outer_args
				}
			}
			index += 1
			if arg == nil {
				return ""
			}
			text := ""
			if is_type {
				text = type_from_ast(p, arg_file, arg, known, depth)
			} else if value, is_integer := integer_constant(p, arg_file, arg, known); is_integer {
				text = fmt.aprint(value)
			} else if arg_ident, is_ident := arg.derived_expr.(^ast.Ident); is_ident {
				text = known[arg_ident.name] or_else (arg_ident.name if arg_ident.name == "true" || arg_ident.name == "false" else "")
			}
			if text == "" {
				return ""
			}
			args[param_name] = text
			append(&texts, text)
		}
	}
	found.args = args
	// When another type already has the name, it's qualified by the package.
	instance := strings.concatenate({found.name, "(", strings.join(texts[:], ", "), ")"})
	found.instance = instance
	for i := 1; (p.type_instances[found.instance] or_else found.value) != found.value; i += 1 {
		found.instance = strings.concatenate({found.file.pkg_name, ".", instance})
		if i > 1 {
			found.instance = fmt.aprintf("%s_%d.%s", found.file.pkg_name, i, instance)
		}
	}
	p.type_instances[found.instance] = found.value
	if found.instance not_in p.types {
		p.types[found.instance] = ""
		append(&p.undefined_types, found)
	}
	return found.instance
}

// Structures which are written differently from `struct {...}` aren't supported.
struct_definition :: proc(
	p: ^Program, file: ^ast.File, type: ^ast.Struct_Type, args: map[string]string = nil, depth := 16,
) -> string {
	if type.poly_params != nil && len(args) == 0 || type.align != nil || type.is_packed || type.is_raw_union || type.is_no_copy ||
	   type.is_all_or_none || type.is_simple {
		return ""
	}
	fields: [dynamic]string
	for field in type.fields.list {
		field_type := type_from_ast(p, file, field.type, args, depth)
		for name in field.names {
			ident, is_ident := name.derived_expr.(^ast.Ident)
			if !is_ident {
				return ""
			}
			append(&fields, strings.concatenate({ident.name, ": ", field_type}))
		}
	}
	return strings.concatenate({"struct {", strings.join(fields[:], ", "), "}"})
}

// The name of a declared type. When another type already has it, it's qualified by the package.
type_name :: proc(p: ^Program, type: Declaration) -> string {
	if name, found := p.type_names[type.value]; found {
		return name
	}
	name := type.name
	for i := 1; (name in p.types) || slice.contains(BASIC_TYPES, name); i += 1 {
		name = strings.concatenate({type.file.pkg_name, ".", type.name})
		if i > 1 {
			name = fmt.aprintf("%s_%d", name, i)
		}
	}
	p.type_names[type.value] = name
	p.types[name] = ""
	append(&p.undefined_types, type)
	return name
}

// Whether the type contains a name qualified by `type_name`. The export writes the name alone, so the type of a variable
// with such a value would be mistaken for another one.
is_qualified :: proc(type: string) -> bool {
	for i in 1 ..< len(type) - 1 {
		if type[i] == '.' && is_name_byte(type[i - 1]) && is_name_byte(type[i + 1]) {
			return true
		}
	}
	return false
}

// Adds definitions of types which aren't exported, because the program never names them, and of structures whose exported
// definitions have only the number of fields. The export writes names of types without packages, so names which mean
// several types there become ambiguous.
complete_types :: proc(p: ^Program) {
	Collector :: struct {
		p:       ^Program,
		file:    ^ast.File,
		types:   map[^ast.Expr]Declaration,
		poly:    [dynamic]string,
		args:    map[string]string, // of the generic structure whose declaration is visited
	}
	// Collects types mentioned in the node, the export replaces aliases by them.
	collect :: proc(c: ^Collector, file: ^ast.File, node: ^ast.Node) {
		add :: proc(c: ^Collector, found: Declaration) {
			if found.value == nil || found.value in c.types {
				return
			}
			c.types[found.value] = found
			#partial switch _ in found.value.derived_expr {
			case ^ast.Struct_Type, ^ast.Enum_Type, ^ast.Distinct_Type, ^ast.Union_Type, ^ast.Bit_Field_Type:
			case:
				collect(c, found.file, found.value)
			}
		}
		old_file, old_args := c.file, c.args
		if c.file != nil {
			c.args = nil
		}
		c.file = file
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				c := (^Collector)(v.data)
				runtime_directory := strings.concatenate({c.p.odin_root, "/base/runtime"})
				#partial switch n in node.derived {
				case ^ast.Proc_Lit:
					ast.walk(v, n.type)
					return nil
				case ^ast.Poly_Type:
					if n.type != nil {
						append(&c.poly, n.type.name)
					}
				case ^ast.Ident:
					add(c, find_named(c.p, c.file, n))
				case ^ast.Call_Expr:
					type_from_ast(c.p, c.file, n, c.args) // it can be an instance which the export doesn't contain
				case ^ast.Selector_Expr:
					if _, is_import := imported_directory(c.p, c.file, n.expr); is_import {
						add(c, find_named(c.p, c.file, n))
					} else {
						ast.walk(v, n.expr)
					}
					return nil
				case ^ast.Implicit:
					if n.tok.kind == .Context {
						add(c, find_in_package(c.p, runtime_directory, "Allocator"))
					}
				case ^ast.Basic_Directive:
					if n.name == "caller_location" {
						add(c, find_in_package(c.p, runtime_directory, "Source_Code_Location"))
					}
				}
				return v
			},
			data = c,
		}
		ast.walk(&visitor, node)
		c.file, c.args = old_file, old_args
	}

	for entity in p.semantics.entities {
		if entity.kind != .Type || entity.file < 0 {
			continue
		}
		file := load_file(p, p.semantics.files[entity.file])
		if file == nil {
			continue
		}
		declared := find_declaration(file, entity.offset)
		if declared.value == nil {
			continue
		}
		type := find_named(p, file, declared.value)
		if type.name == "" {
			type.name = declared.name
		}
		if type.value != nil && type.name == entity.name && entity.name in p.types {
			p.type_names[type.value] = type.name
		}
	}
	for name in ([]string{"Allocator", "Allocator_Error"}) { // they are always known
		type := find_in_package(p, strings.concatenate({p.odin_root, "/base/runtime"}), name)
		p.type_names[type.value] = name
	}

	// Types of entities from other packages.
	for entity in p.semantics.entities {
		// Files of the checked package come first.
		if entity.file < len(p.semantics.exported) || entity.type < 0 {
			continue
		}
		text := p.semantics.types[entity.type]
		if strings.has_prefix(text, "enum ") {
			continue
		}
		collector := Collector{p = p}
		if file := load_file(p, p.semantics.files[entity.file]); file != nil {
			Finder :: struct {
				offset: int,
				decl:   ^ast.Value_Decl, // the innermost one
			}
			finder := Finder{offset = entity.offset}
			visitor := ast.Visitor {
				visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
					if node == nil {
						return nil
					}
					finder := (^Finder)(v.data)
					if decl, is_decl := node.derived.(^ast.Value_Decl); is_decl {
						if decl.pos.offset <= finder.offset && finder.offset < decl.end.offset {
							finder.decl = decl
						}
					}
					return v
				},
				data = &finder,
			}
			for decl in file.decls {
				ast.walk(&visitor, decl)
			}
			if finder.decl != nil {
				if entity.kind == .Type && len(finder.decl.values) == 1 {
					collector.args = instance_args(finder.decl.values[0], entity.name)
				}
				collect(&collector, file, finder.decl)
				if entity.kind == .Type && len(finder.decl.values) == 1 { // the text is the definition
					type := find_named(p, file, finder.decl.values[0])
					for type.value != nil {
						collect(&collector, type.file, type.value)
						distinct_type := type.value.derived_expr.(^ast.Distinct_Type) or_break
						type = find_named(p, type.file, distinct_type.type)
					}
				}
			}
		}

		for i := 0; i < len(text); {
			start := i
			for i < len(text) && is_name_byte(text[i]) {
				i += 1
			}
			name := text[start:i]
			if name == "" {
				i += 1
				continue
			}
			if name != "proc" && i < len(text) && text[i] == '(' { // arguments are checked later
				instance := text[start:closing_bracket(text, i) + 1]
				if strings.contains(instance, "$") {
					continue
				}
				is_found, is_wrong := false, false
				for value, type in collector.types {
					if type.name == name && generic_struct(value) != nil {
						is_found = true
						is_wrong ||= (p.type_instances[instance] or_else value) != value
					}
				}
				if is_wrong || !is_found && !(instance in p.type_entities && len(collector.poly) > 0) {
					p.types[instance] = ""
				}
				continue
			}
			is_field := i < len(text) && text[i] == ':'
			is_parameter := start > 0 && text[start - 1] == '$'
			if is_field || is_parameter || slice.contains(collector.poly[:], name) {
				continue
			}
			index, is_exported := p.type_entities[name]
			if slice.contains(BASIC_TYPES, name) {
				if is_exported && p.semantics.entities[index].file >= 0 {
					p.types[name] = ""
				}
				continue
			}
			is_found, is_wrong := false, false
			for _, type in collector.types {
				if type.name == name {
					is_found = true
					is_wrong ||= type_name(p, type) != name
				}
			}
			// Arguments can bring types of the program to generic procedures.
			if is_wrong || !is_found && !(is_exported && len(collector.poly) > 0) {
				p.types[name] = "" // it can also be a keyword
			}
		}
	}

	// Generic structures which only types of library procedures mention, like `Permutation_Iterator(T)` in `core:slice`.
	Instance_Finder :: struct {
		p:         ^Program,
		file:      ^ast.File,
		args:      map[string]string,
		ambiguous: [dynamic]string,
	}
	instance_finder := Instance_Finder{p = p}
	for index, instance in p.instances {
		entity := &p.semantics.entities[index]
		file := load_file(p, p.semantics.files[entity.file]) if entity.file >= len(p.semantics.exported) else nil
		declaration := find_declaration(file, entity.offset) if file != nil else {}
		if declaration.value == nil {
			continue
		}
		instance_finder.file, instance_finder.args = file, nil
		for name, value in instance.values {
			instance_finder.args[name] = value.constant if value.constant != "" else value.type
		}
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				if call, is_call := node.derived.(^ast.Call_Expr); is_call {
					f := (^Instance_Finder)(v.data)
					name := instance_from_ast(f.p, f.file, call, f.args, 16)
					if is_qualified(name) { // variables have the type without the package
						exported: [dynamic]byte
						for c in transmute([]byte)name {
							if c != '.' {
								append(&exported, c)
								continue
							}
							for len(exported) > 0 && is_name_byte(exported[len(exported) - 1]) {
								pop(&exported)
							}
						}
						append(&f.ambiguous, string(exported[:]))
					}
				}
				return v
			},
			data = &instance_finder,
		}
		ast.walk(&visitor, declaration.value.derived_expr.(^ast.Proc_Lit).type)
	}

	for name, index in p.type_entities {
		if strings.has_suffix(p.types[name], "fields...}") {
			entity := &p.semantics.entities[index]
			if entity.file < 0 { // it's generic
				p.types[name] = ""
				continue
			}
			file := load_file(p, p.semantics.files[entity.file])
			type := find_declaration(file, entity.offset) if file != nil else {}
			for type.value != nil {
				type = find_named(p, type.file, type.value)
				distinct_type := type.value.derived_expr.(^ast.Distinct_Type) or_break
				type.value = distinct_type.type
			}
			struct_type: ^ast.Struct_Type
			if type.value != nil {
				struct_type, _ = type.value.derived_expr.(^ast.Struct_Type)
			}
			args := instance_args(struct_type, name) if struct_type != nil else nil
			p.types[name] = struct_definition(p, type.file, struct_type, args) if struct_type != nil else ""
		}
	}

	// Definitions can add more types.
	for i := 0; i < len(p.undefined_types); i += 1 {
		type := p.undefined_types[i]
		definition := ""
		#partial switch e in type.value.derived_expr {
		case ^ast.Struct_Type:
			definition = struct_definition(p, type.file, e, type.args)
		case ^ast.Distinct_Type:
			definition = type_from_ast(p, type.file, e.type)
		case ^ast.Enum_Type:
			base := type_from_ast(p, type.file, e.base_type) if e.base_type != nil else "int"
			names := make([]string, len(e.fields))
			for field, j in e.fields {
				named, is_named := field.derived_expr.(^ast.Field_Value)
				names[j] = type.file.src[field.pos.offset:named.field.end.offset if is_named else field.end.offset]
			}
			if base != "" {
				definition = strings.concatenate({"enum ", base, " {", strings.join(names, ", "), "}"})
			}
		}
		p.types[type.instance if type.instance != "" else p.type_names[type.value]] = definition
	}
	for name in instance_finder.ambiguous {
		p.types[name] = ""
	}
}

// Arguments of `List(int)` by names of parameters, `type` is its declaration. Empty for other types.
instance_args :: proc(type: ^ast.Expr, instance: string) -> (args: map[string]string) {
	open := strings.index_byte(instance, '(')
	struct_type := generic_struct(type)
	if open < 0 || struct_type == nil {
		return
	}
	texts := split_list(instance[open + 1:closing_bracket(instance, open)])
	index := 0
	for field in struct_type.poly_params.list {
		for name in field.names {
			param := name
			if poly, is_poly := param.derived_expr.(^ast.Poly_Type); is_poly {
				param = poly.type
			}
			if ident, is_ident := param.derived_expr.(^ast.Ident); is_ident && index < len(texts) {
				args[ident.name] = texts[index]
			}
			index += 1
		}
	}
	return
}

// Replaces names by their definitions.
resolve_type :: proc(p: ^Program, type: string) -> (definition: string, kind: Type_Kind) {
	t := type
	for _ in 0 ..< 16 {
		t = strings.trim_prefix(t, "distinct ")
		switch {
		case t == ALLOCATOR_DEFINITION:
			return t, .Allocator
		case strings.has_prefix(t, "^"):
			return t, .Pointer
		case strings.has_prefix(t, "[]"):
			return t, .Slice
		case strings.has_prefix(t, "[dynamic]"):
			return t, .Dynamic
		case is_elements(t):
			return t, .Array
		case strings.has_prefix(t, "[") && '0' <= t[1] && t[1] <= '9':
			return t, .Array
		case strings.has_prefix(t, "struct {"):
			return t, .Struct
		case strings.has_prefix(t, "enum "):
			return t, .Enum
		}
		next, found := p.types[t]
		if found && next != t {
			t = next // empty when ambiguous
			continue
		}
		switch t {
		case "untyped nil":
			return t, .Nil
		case "bool", "b8", "b16", "b32", "b64", "untyped bool", "untyped boolean":
			return t, .Boolean
		case "byte":
			return "u8", .Number
		case "string", "untyped string":
			return t, .String
		case "int", "uint", "uintptr", "rune", "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128",
		     "f16", "f32", "f64", "untyped integer", "untyped float", "untyped rune":
			return t, .Number
		}
		return "", .Unknown
	}
	return "", .Unknown
}

// Fields of a structure in the order of declaration, their `type` is empty when it isn't known.
struct_fields :: proc(p: ^Program, type: string) -> []Variable {
	definition, kind := resolve_type(p, type)
	if kind != .Struct {
		return nil
	}
	fields: [dynamic]Variable
	for field in split_list(definition[len("struct {"):len(definition) - 1]) {
		if colon := strings.index_byte(field, ':'); colon >= 0 {
			append(&fields, Variable{name = field[:colon], type = strings.trim_space(field[colon + 1:]), entity = -1})
		}
	}
	return fields[:]
}

// The type of elements of an array, a dynamic array, a slice or a string, empty for other types.
element_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	#partial switch kind {
	case .Slice, .Dynamic, .Array:
		return definition[strings.index_byte(definition, ']') + 1:]
	case .String:
		return "u8"
	}
	return ""
}

// The type `[4]int` of `[4]int` or `^[4]int`, otherwise empty.
array_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	if kind == .Pointer {
		definition, kind = resolve_type(p, definition[1:])
	}
	return definition if kind == .Array else ""
}

// Pointers to arrays, dynamic arrays, slices and strings can be indexed directly, the result is then the type to which they
// point.
indexed_type :: proc(p: ^Program, type: string) -> string {
	if definition, kind := resolve_type(p, type); kind == .Pointer {
		#partial switch _, pointed_kind := resolve_type(p, definition[1:]); pointed_kind {
		case .Array, .Dynamic, .Slice, .String:
			return definition[1:]
		}
	}
	return type
}

array_length :: proc(definition: string) -> i128 {
	length, ok := strconv.parse_i128(definition[1:strings.index_byte(definition, ']')])
	assert(ok)
	return length
}

// The type of `value.name`, where `value` is a structure or a pointer to one. Fields found through `using` don't count.
field_type :: proc(p: ^Program, value_type, name: string) -> (type: string, ok: bool) {
	struct_type := value_type
	if definition, kind := resolve_type(p, struct_type); kind == .Pointer {
		struct_type = definition[1:]
	}
	for field in struct_fields(p, struct_type) {
		if field.name == name {
			return field.type, true
		}
	}
	return "", false
}

// Whether values of the type surely take some memory.
has_size :: proc(p: ^Program, type: string) -> bool {
	definition, kind := resolve_type(p, type)
	if kind == .Array {
		return (is_elements(definition) || array_length(definition) > 0) && has_size(p, element_type(p, type))
	}
	if kind == .Struct {
		if index, found := p.type_entities[type]; found {
			return p.semantics.entities[index].size > 0
		}
		for field in struct_fields(p, type) {
			if has_size(p, field.type) {
				return true
			}
		}
		return false
	}
	return kind != .Unknown && kind != .Nil
}

// Whether values of the type surely contain neither pointers nor allocators.
is_plain :: proc(p: ^Program, type: string) -> bool {
	_, kind := resolve_type(p, type)
	#partial switch kind {
	case .Boolean, .Number, .Enum:
		return true
	case .Array:
		return is_plain(p, element_type(p, type))
	case .Struct:
		fields := struct_fields(p, type)
		for field in fields {
			is_plain(p, field.type) or_return
		}
		return len(fields) > 0
	}
	return false
}

is_float :: proc(p: ^Program, type: string) -> bool {
	switch definition, _ := resolve_type(p, type); definition {
	case "f16", "f32", "f64", "untyped float":
		return true
	}
	return false
}

// Values of an integer or an enumeration. `word_bits` is the size of `int`, which depends on the target. Returns false for
// types without a size and for `u128`, whose values don't fit.
integer_range :: proc(p: ^Program, type: string, word_bits: uint) -> (low, high: i128, ok: bool) {
	definition, kind := resolve_type(p, type)
	if kind == .Enum { // `enum u8 {A, B}`
		definition = strings.trim_prefix(definition, "enum ")
		definition, _ = resolve_type(p, definition[:strings.index_byte(definition, ' ')])
	}
	bits: uint
	switch definition {
	case "int", "uint", "uintptr":
		bits = word_bits
	case "i8", "u8":
		bits = 8
	case "i16", "u16":
		bits = 16
	case "i32", "u32", "rune":
		bits = 32
	case "i64", "u64":
		bits = 64
	case "i128":
		return min(i128), max(i128), true
	case:
		return
	}
	if definition[0] == 'u' {
		return 0, 1 << bits - 1, true
	}
	return -(1 << (bits - 1)), 1 << (bits - 1) - 1, true
}

// Whether assertions can use values of the type as numbers.
is_integer :: proc(p: ^Program, type: string) -> bool {
	definition, kind := resolve_type(p, type)
	_, _, has_range := integer_range(p, type, word_bits = 64)
	is_untyped := definition == "untyped integer" || definition == "untyped rune"
	return kind == .Number && (is_untyped || has_range && definition != "i128")
}

is_same_type :: proc(p: ^Program, a, b: string, depth := 16) -> bool {
	if a == b || depth == 0 { // `A :: ^B` and `B :: ^A` never differ
		return a == b
	}
	a_definition, a_kind := resolve_type(p, a)
	b_definition, b_kind := resolve_type(p, b)
	if a_kind != b_kind {
		return false
	}
	#partial switch a_kind {
	case .Unknown:
		return false
	case .Pointer:
		return is_same_type(p, a_definition[1:], b_definition[1:], depth - 1)
	case .Slice:
		return is_same_type(p, a_definition[2:], b_definition[2:], depth - 1)
	case .Dynamic, .Array:
		a_end, b_end := strings.index_byte(a_definition, ']') + 1, strings.index_byte(b_definition, ']') + 1
		return a_definition[:a_end] == b_definition[:b_end] &&
		       is_same_type(p, a_definition[a_end:], b_definition[b_end:], depth - 1)
	}
	return a_definition == b_definition
}

// Memory of a slice or a string has a type like `[..]int`, it's an array with an unknown length. Memory of a dynamic array
// has another type, because only the dynamic array can free it.
ELEMENTS :: "[..]"
DYNAMIC_ELEMENTS :: "[..dynamic]"

is_elements :: proc(type: string) -> bool {
	return strings.has_prefix(type, ELEMENTS) || strings.has_prefix(type, DYNAMIC_ELEMENTS)
}

// Parameters and results of a procedure type.
proc_types :: proc(type: string) -> (params, results: []string) {
	open := strings.index_byte(type, '(')
	close := closing_bracket(type, open)
	params = split_list(type[open + 1:close])
	rest := strings.trim_space(type[close + 1:])
	if !strings.has_prefix(rest, "->") {
		return
	}
	rest = strings.trim_space(rest[2:])
	if strings.has_prefix(rest, "(") && closing_bracket(rest, 0) == len(rest) - 1 {
		return params, split_list(rest[1:len(rest) - 1])
	}
	results = make([]string, 1)
	results[0] = rest
	return
}

closing_bracket :: proc(s: string, open: int) -> int {
	depth := 0
	for i in open ..< len(s) {
		switch s[i] {
		case '(', '[', '{':
			depth += 1
		case ')', ']', '}':
			depth -= 1
			if depth == 0 {
				return i
			}
		}
	}
	return len(s)
}

// Splits on commas outside of brackets.
split_list :: proc(s: string) -> []string {
	parts: [dynamic]string
	depth, start := 0, 0
	for i in 0 ..< len(s) {
		switch s[i] {
		case '(', '[', '{':
			depth += 1
		case ')', ']', '}':
			depth -= 1
		case ',':
			if depth == 0 {
				append(&parts, strings.trim_space(s[start:i]))
				start = i + 1
			}
		}
	}
	if last := strings.trim_space(s[start:]); last != "" {
		append(&parts, last)
	}
	return parts[:]
}
