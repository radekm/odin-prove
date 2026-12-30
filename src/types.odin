package odin_prove

import "core:odin/ast"
import "core:os"
import "core:path/filepath"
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
	definition := p.semantics.types[entity.type]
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

// Other packages can use a type which the program never names, so it isn't exported. When an exported type has the same
// name, for example one of the program, it would be mistaken for it, so the name becomes ambiguous.
find_ambiguous_types :: proc(p: ^Program) {
	// Whether the type `name` of the package is exported, maybe under the same name from another package.
	is_exported :: proc(p: ^Program, directory, name: string) -> bool {
		if directory == strings.concatenate({p.odin_root, "/base/runtime"}) {
			if name == "Allocator" || name == "Allocator_Error" {
				return true // they are always known
			}
		}
		for entity in p.semantics.entities {
			if entity.kind == .Type && entity.name == name && entity.file >= 0 {
				if filepath.dir(p.semantics.files[entity.file]) == directory {
					return true
				}
			}
		}
		entries, _ := os.read_all_directory_by_path(directory, context.allocator)
		for entry in entries {
			file := load_file(p, entry.fullpath) if filepath.ext(entry.name) == ".odin" else nil
			if file == nil {
				continue
			}
			for decl in file.decls {
				alias, is_value := decl.derived_stmt.(^ast.Value_Decl)
				if !is_value || len(alias.names) != 1 || len(alias.values) != 1 {
					continue
				}
				ident, _ := alias.names[0].derived_expr.(^ast.Ident)
				selector, is_selector := alias.values[0].derived_expr.(^ast.Selector_Expr)
				if ident != nil && ident.name == name && is_selector && selector.field.name == name {
					target, _ := imported_directory(p, file, selector.expr)
					return target != "" && target != directory && is_exported(p, target, name)
				}
			}
		}
		return false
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

	Use :: struct {
		file: int,
		name: string,
	}
	visited: map[Use]struct{}
	for entity in p.semantics.entities {
		// Files of the checked package come first.
		if entity.file < len(p.semantics.exported) || entity.type < 0 {
			continue
		}
		text := p.semantics.types[entity.type]
		if strings.has_prefix(text, "enum ") {
			continue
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
			use := Use{entity.file, name}
			is_field := i < len(text) && text[i] == ':'
			if is_field || use in visited || name not_in p.type_entities && name != "Allocator" && name != "Allocator_Error" {
				continue
			}
			if index, found := p.type_entities[name]; found && p.semantics.entities[index].file < 0 {
				continue // a basic type
			}
			visited[use] = {}

			Finder :: struct {
				p:        ^Program,
				file:     ^ast.File,
				name:     string,
				is_poly:  bool,
				is_own:   bool, // the name is used without a package
				is_wrong: bool,
			}
			path := p.semantics.files[entity.file]
			finder := Finder{p = p, file = load_file(p, path), name = name}
			visitor := ast.Visitor {
				visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
					if node == nil {
						return nil
					}
					finder := (^Finder)(v.data)
					#partial switch n in node.derived {
					case ^ast.Poly_Type:
						finder.is_poly ||= n.type != nil && n.type.name == finder.name
					case ^ast.Ident:
						finder.is_own ||= n.name == finder.name
					case ^ast.Selector_Expr:
						if n.field == nil || n.field.name != finder.name {
							return v
						}
						directory, is_import := imported_directory(finder.p, finder.file, n.expr)
						if is_import {
							finder.is_wrong ||= directory == "" || !is_exported(finder.p, directory, finder.name)
						} else {
							ast.walk(v, n.expr) // it's a field
						}
						return nil
					}
					return v
				},
				data = &finder,
			}
			if finder.file != nil {
				for decl in finder.file.decls {
					ast.walk(&visitor, decl)
				}
			}
			is_wrong := finder.file == nil || finder.is_wrong
			is_wrong ||= finder.is_own && !finder.is_poly && !is_exported(p, filepath.dir(path), name)
			if is_wrong {
				p.types[name] = ""
			}
		}
	}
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

// Fields of a structure in the order of declaration, their `type` is empty when the export doesn't contain it.
struct_fields :: proc(p: ^Program, type: string) -> []Variable {
	definition, kind := resolve_type(p, type)
	if kind != .Struct {
		return nil
	}
	fields: [dynamic]Variable
	if strings.has_suffix(definition, "fields...}") {
		struct_type := type
		for {
			next := p.types[struct_type]
			if next == definition || next == "" {
				break
			}
			struct_type = next
		}
		index, found := p.type_entities[struct_type]
		if !found {
			return nil
		}
		for field in p.semantics.entities[index].fields {
			append(&fields, Variable{name = field.name, entity = -1})
		}
		return fields[:]
	}
	for field in split_list(definition[len("struct {"):len(definition) - 1]) {
		if colon := strings.index_byte(field, ':'); colon >= 0 {
			append(&fields, Variable{name = field[:colon], type = strings.trim_space(field[colon + 1:]), entity = -1})
		}
	}
	return fields[:]
}

// The type of elements of an array, a slice or a string, empty for other types.
element_type :: proc(p: ^Program, type: string) -> string {
	definition, kind := resolve_type(p, type)
	#partial switch kind {
	case .Slice, .Array:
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

// Pointers to arrays, slices and strings can be indexed directly, the result is then the type to which they point.
indexed_type :: proc(p: ^Program, type: string) -> string {
	if definition, kind := resolve_type(p, type); kind == .Pointer {
		#partial switch _, pointed_kind := resolve_type(p, definition[1:]); pointed_kind {
		case .Array, .Slice, .String:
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
		index, found := p.type_entities[type]
		return found && p.semantics.entities[index].size > 0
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
	case .Array:
		a_end, b_end := strings.index_byte(a_definition, ']') + 1, strings.index_byte(b_definition, ']') + 1
		return a_definition[:a_end] == b_definition[:b_end] &&
		       is_same_type(p, a_definition[a_end:], b_definition[b_end:], depth - 1)
	}
	return a_definition == b_definition
}

// Memory of a slice or a string has a type like `[..]int`, it's an array with an unknown length.
ELEMENTS :: "[..]"

is_elements :: proc(type: string) -> bool {
	return strings.has_prefix(type, ELEMENTS)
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
