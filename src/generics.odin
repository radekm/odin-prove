package odin_prove

import "core:encoding/json"
import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import tool_format "core:odin/tool-format"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"

// Names added to the source code contain it. The number after it belongs to an instance.
GENERATED_PREFIX :: "odin_prove_"

MAX_INSTANTIATION_ROUNDS :: 50

// A generic procedure with concrete types. The export doesn't tell its uses apart, so the compiler gets the source code
// with a copy of the procedure for each of them, see `instantiate`.
Instance :: struct {
	id:          int,
	declaration: Generic_Declaration,
	outer:       int, // the instance whose body contains the declaration, -1 when there is none
	text:        string, // `T = int, N = 3`, also for `outer`
	params:      []string, // types
	results:     []string,
	values:      map[string]Instance_Value, // of `$T` and `$N`
	is_complete: bool, // the fields above are set
	is_shared:   bool, // several uses have the same types
}

Instance_Value :: struct {
	type:     string, // `T` itself when it's a type
	constant: string, // the way it's exported, only for constants
}

Generic_Declaration :: struct {
	path: string,
	decl: ^ast.Value_Decl, // from the original source code
	name: ^ast.Ident,
	lit:  ^ast.Proc_Lit,
}

// The source code given to the compiler. It's the original one, where names of called instances are replaced and the
// instances follow the original declarations.
Generated_File :: struct {
	original: string,
	text:     string,
	segments: []Segment, // of the whole `text`
}

Segment :: struct {
	start:       int, // in `text`
	origin, end: int, // the range in `original`, its length can differ when it isn't a copy
	is_copy:     bool,
	instance:    int, // whose body or header it is, -1 when it's outside of them
}

// Something in the original source code, in one of its copies.
Source_Place :: struct {
	path:     string,
	offset:   int,
	instance: int, // -1 outside of instances
}

// The parser doesn't find `$T` in `^Box($T)`.
is_generic :: proc(lit: ^ast.Proc_Lit) -> bool {
	found := false
	visitor := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node != nil {
				_, is_poly := node.derived.(^ast.Poly_Type)
				(^bool)(v.data)^ ||= is_poly
			}
			return v
		},
		data = &found,
	}
	if lit.type.params != nil {
		ast.walk(&visitor, lit.type.params)
	}
	return found
}

origin_of :: proc(p: ^Program, path: string, offset: int) -> Source_Place {
	file := p.generated[path]
	if file == nil || len(file.segments) == 0 {
		return {path, offset, -1}
	}
	original, _ := original_range(p, path, offset, offset)
	return {path, original, find_segment(file, offset).instance}
}

find_segment :: proc(file: ^Generated_File, offset: int) -> Segment {
	i, found := slice.binary_search_by(file.segments, offset, proc(segment: Segment, offset: int) -> slice.Ordering {
		return slice.cmp(segment.start, offset)
	})
	return file.segments[i if found else max(i - 1, 0)]
}

// The range of the original source code from which the range of `text` was made.
original_range :: proc(p: ^Program, path: string, start, end: int) -> (original_start, original_end: int) {
	file := p.generated[path]
	if file == nil || len(file.segments) == 0 {
		return start, end
	}
	first := find_segment(file, start)
	original_start = first.origin + (start - first.start if first.is_copy else 0)
	if end <= start {
		return original_start, original_start
	}
	last := find_segment(file, end - 1)
	return original_start, last.origin + end - last.start if last.is_copy else last.end
}

original_pos :: proc(p: ^Program, pos: tokenizer.Pos) -> tokenizer.Pos {
	file := p.generated[pos.file]
	if file == nil {
		return pos
	}
	offset, _ := original_range(p, pos.file, pos.offset, pos.offset)
	line_start := strings.last_index_byte(file.original[:offset], '\n') + 1
	return {pos.file, offset, strings.count(file.original[:offset], "\n") + 1, offset - line_start + 1}
}

position_text :: proc(p: ^Program, pos: tokenizer.Pos) -> string {
	original := original_pos(p, pos)
	return fmt.aprintf("%d:%d", original.line, original.column)
}

// Code as it's written in the program.
source_text :: proc(p: ^Program, file: ^ast.File, start, end: int) -> string {
	original_start, original_end := original_range(p, file.fullpath, start, min(end, len(file.src)))
	generated := p.generated[file.fullpath]
	return (generated.original if generated != nil else file.src)[original_start:original_end]
}

// Replaces `p.semantics` by the one of the source code with an instance for each use of generic procedures of the checked
// package and of libraries with different types. What the compiler refuses stays without an instance and calls of it are
// reported later.
instantiate :: proc(p: ^Program) {
	Generator :: struct {
		p:            ^Program,
		declarations: map[Source_Place]Generic_Declaration, // by names, `instance` is always -1
		bodies:       map[Source_Place]^ast.Proc_Lit, // the innermost generic procedure or nil, by names which can be replaced
		instances:    [dynamic]^Instance,
		merged:       map[int]int, // instances which aren't needed, because others have the same types
		uses:         map[Source_Place]int, // instances by replaced names
		constants:    map[Source_Place]struct{}, // names of `$N` in headers, `instance` is always -1
	}
	Parameter :: struct {
		name:        string, // without `$`
		is_constant: bool,
	}
	Collector :: struct {
		using g:    ^Generator,
		path:       string,
		outer:      ^ast.Proc_Lit, // the innermost generic one
		is_library: bool, // calls there aren't replaced, because bodies of its procedures aren't verified
	}
	Writer :: struct {
		using g:  ^Generator,
		path:     string,
		src:      string,
		text:     strings.Builder,
		segments: [dynamic]Segment,
	}

	// The type without `$`, so it can be used in the body.
	type_source :: proc(src: string, type: ^ast.Expr) -> string {
		Replacer :: struct {
			src:  string,
			pos:  int,
			text: strings.Builder,
		}
		replacer := Replacer{src = src, pos = type.pos.offset}
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				if poly, is_poly := node.derived.(^ast.Poly_Type); is_poly {
					r := (^Replacer)(v.data)
					strings.write_string(&r.text, r.src[r.pos:poly.pos.offset])
					strings.write_string(&r.text, poly.type.name)
					r.pos = poly.end.offset
					return nil
				}
				return v
			},
			data = &replacer,
		}
		ast.walk(&visitor, type)
		strings.write_string(&replacer.text, src[replacer.pos:type.end.offset])
		return strings.to_string(replacer.text)
	}

	// Finds `$T` and `$N` in the declaration.
	find_parameters :: proc(g: ^Generator, declaration: Generic_Declaration) -> []Parameter {
		Finder :: struct {
			using g:     ^Generator,
			path:        string,
			parameters:  [dynamic]Parameter,
			is_constant: bool,
		}
		visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			f := (^Finder)(v.data)
			constants: [2]^ast.Expr
			#partial switch n in node.derived {
			case ^ast.Poly_Type:
				for parameter in f.parameters {
					if parameter.name == n.type.name {
						return v
					}
				}
				// Arguments of generic structures can be both.
				is_constant := f.is_constant || Source_Place{f.path, n.type.pos.offset, -1} in f.constants
				append(&f.parameters, Parameter{n.type.name, is_constant})
				return v
			case ^ast.Field:
				is_type := false
				if n.type != nil {
					_, is_type = n.type.derived_expr.(^ast.Typeid_Type)
				}
				was_constant := f.is_constant
				f.is_constant = !is_type
				for name in n.names {
					ast.walk(v, name)
				}
				f.is_constant = was_constant
				if n.type != nil {
					ast.walk(v, n.type)
				}
				return nil
			case ^ast.Call_Expr:
				// The export doesn't tell it for procedures which are called only through a group.
				found := find_named(f.p, load_file(f.p, f.path), n.expr)
				struct_type := generic_struct(found.value) if found.value != nil else nil
				if struct_type == nil {
					return v
				}
				Struct_Param :: struct {
					name:    string,
					is_type: bool,
				}
				params: [dynamic]Struct_Param
				for field in struct_type.poly_params.list {
					is_type := false
					if field.type != nil {
						_, is_type = field.type.derived_expr.(^ast.Typeid_Type)
					}
					for name in field.names {
						poly, is_poly := name.derived_expr.(^ast.Poly_Type)
						ident, _ := name.derived_expr.(^ast.Ident)
						append(&params, Struct_Param{poly.type.name if is_poly else ident.name, is_type})
					}
				}
				was_constant := f.is_constant
				for arg, i in n.args {
					field_name: ^ast.Ident
					if named, is_named := arg.derived_expr.(^ast.Field_Value); is_named {
						field_name, _ = named.field.derived_expr.(^ast.Ident)
					}
					for param, j in params {
						if field_name.name == param.name if field_name != nil else i == j {
							f.is_constant = !param.is_type
						}
					}
					ast.walk(v, arg)
					f.is_constant = was_constant
				}
				return nil
			case ^ast.Array_Type:
				constants[0] = n.len
			case ^ast.Matrix_Type:
				constants = {n.row_count, n.column_count}
			case ^ast.Fixed_Capacity_Dynamic_Array_Type:
				constants[0] = n.capacity
			}
			for constant in constants {
				if constant != nil {
					was_constant := f.is_constant
					f.is_constant = true
					ast.walk(v, constant)
					f.is_constant = was_constant
				}
			}
			return v
		}
		finder := Finder{g = g, path = declaration.path}
		visitor := ast.Visitor{visit, &finder}
		ast.walk(&visitor, declaration.lit.type.params)
		return finder.parameters[:]
	}

	collect :: proc(g: ^Generator, path: string, file: ^ast.File, is_library: bool) {
		collector := Collector{g, path, nil, is_library}
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				c := (^Collector)(v.data)
				#partial switch n in node.derived {
				case ^ast.Proc_Group:
					return nil // it must still contain the original procedures
				case ^ast.Ident:
					if !c.is_library {
						c.bodies[{c.path, n.pos.offset, -1}] = c.outer
					}
				case ^ast.Proc_Lit:
					if is_generic(n) && n.body != nil {
						outer := c.outer
						c.outer = n
						ast.walk(v, n.body)
						c.outer = outer
						return nil // names in the header are resolved for each use
					}
				case ^ast.Value_Decl:
					if n.is_mutable || len(n.names) != 1 || len(n.values) != 1 {
						break
					}
					#partial switch value in n.values[0].derived_expr {
					case ^ast.Ident, ^ast.Selector_Expr:
						return nil // another name of a procedure, its calls lead directly to the procedure
					}
					name, _ := n.names[0].derived_expr.(^ast.Ident)
					lit, _ := n.values[0].derived_expr.(^ast.Proc_Lit)
					if name != nil && lit != nil && is_generic(lit) && lit.body != nil {
						c.declarations[{c.path, name.pos.offset, -1}] = {c.path, n, name, lit}
					}
				}
				return v
			},
			data = &collector,
		}
		for decl in file.decls {
			ast.walk(&visitor, decl)
		}
	}

	// Writes the part of the original source code between the offsets with everything that is replaced or added there.
	write_source :: proc(w: ^Writer, start, end, instance: int) {
		add :: proc(w: ^Writer, text: string, origin, end: int, is_copy: bool, instance: int) {
			if text != "" {
				append(&w.segments, Segment{len(w.text.buf), origin, end, is_copy, instance})
				strings.write_string(&w.text, text)
			}
		}
		Change :: struct {
			offset: int,
			end:    int, // of the replaced name, the same as `offset` when something is added
			text:   string,
			added:  ^Instance,
		}
		changes: [dynamic]Change
		for use, id in w.uses {
			if use.path == w.path && use.instance == instance && start <= use.offset && use.offset < end {
				id := id
				for (id in w.merged) {
					id = w.merged[id]
				}
				change := Change{offset = use.offset, end = use.offset}
				for change.end < end && is_name_byte(w.src[change.end]) { // it can be the name of a group
					change.end += 1
				}
				change.text = fmt.aprintf("%s_%s%d", w.instances[id].declaration.name.name, GENERATED_PREFIX, id)
				append(&changes, change)
			}
		}
		for added in w.instances {
			offset := added.declaration.decl.end.offset
			if added.id not_in w.merged && added.declaration.path == w.path && added.outer == instance &&
			   start < offset && offset <= end {
				append(&changes, Change{offset = offset, end = offset, added = added})
			}
		}
		slice.sort_by(changes[:], proc(a, b: Change) -> bool {
			a_id, b_id := a.added.id if a.added != nil else -1, b.added.id if b.added != nil else -1
			return a.offset < b.offset || a.offset == b.offset && a_id < b_id
		})

		pos := start
		for change in changes {
			add(w, w.src[pos:change.offset], pos, change.offset, true, instance)
			pos = change.end
			if change.added == nil {
				add(w, change.text, change.offset, change.end, false, instance)
				continue
			}

			id := change.added.id
			decl, name, lit := change.added.declaration.decl, change.added.declaration.name, change.added.declaration.lit
			b := strings.builder_make()
			strings.write_string(&b, "\n")
			for attribute in decl.attributes {
				for elem in attribute.elems {
					named := elem
					if value, is_value := elem.derived_expr.(^ast.Field_Value); is_value {
						named = value.field
					}
					if ident, is_ident := named.derived_expr.(^ast.Ident); !is_ident || ident.name != "private" {
						fmt.sbprintfln(&b, "@(%s)", w.src[elem.pos.offset:elem.end.offset])
					}
				}
			}
			fmt.sbprintf(&b, "%s_%s%d", name.name, GENERATED_PREFIX, id)
			add(w, strings.to_string(b), name.pos.offset, name.end.offset, false, id)
			body := lit.body.pos.offset + 1
			add(w, w.src[name.end.offset:body], name.end.offset, body, true, id)

			// Only variables and constants of the body have concrete types in the export.
			b = strings.builder_make()
			separator := "; "
			if block := lit.body.derived_stmt.(^ast.Block_Stmt); len(block.stmts) > 0 {
				before := w.src[body:block.stmts[0].pos.offset]
				if line_end := strings.last_index_byte(before, '\n'); line_end >= 0 {
					separator = "\n" // `core:odin/parser` needs the same indentation as the next statement has
					for indentation := before[line_end + 1:]; indentation != ""; indentation = indentation[1:] {
						if indentation[0] != ' ' && indentation[0] != '\t' {
							break
						}
						separator = strings.concatenate({separator, indentation[:1]})
					}
				}
			} else {
				separator = "\n\t"
			}
			strings.write_string(&b, separator if separator != "; " else " ")
			for parameter in find_parameters(w, change.added.declaration) {
				probe := fmt.aprintf("%s%d_value_%s", GENERATED_PREFIX, id, parameter.name)
				if parameter.is_constant {
					fmt.sbprintf(&b, "%s :: %s%s", probe, parameter.name, separator)
				} else {
					fmt.sbprintf(&b, "%s: ^%s%s_ = %s%s", probe, parameter.name, separator, probe, separator)
				}
			}
			for fields, i in ([]^ast.Field_List{lit.type.params, lit.type.results}) {
				if fields == nil {
					continue
				}
				index := 0
				for field in fields.list {
					for j in 0 ..< max(len(field.names), 1) {
						probe := fmt.aprintf("%s%d_%s_%d", GENERATED_PREFIX, id, "param" if i == 0 else "result", index)
						index += 1
						if len(field.names) > 0 {
							if _, is_constant := field.names[j].derived_expr.(^ast.Poly_Type); is_constant {
								continue
							}
							if ident, is_ident := field.names[j].derived_expr.(^ast.Ident); is_ident && ident.name != "_" {
								fmt.sbprintf(&b, "%s: ^type_of(%s)%s_ = %s%s", probe, ident.name, separator, probe, separator)
								continue
							}
						}
						if field.type != nil {
							fmt.sbprintf(&b, "%s: ^%s%s_ = %s%s", probe, type_source(w.src, field.type), separator, probe, separator)
						}
					}
				}
			}
			add(w, strings.to_string(b), body, body, false, id)
			write_source(w, body, decl.end.offset, id)
		}
		add(w, w.src[pos:end], pos, end, true, instance)
	}

	g := Generator{p = p}
	files := make(map[string]string) // original ones by paths
	exported_count := len(p.semantics.exported)
	package_paths := make([]string, exported_count)
	for exported, i in p.semantics.exported {
		path := p.semantics.files[exported.file]
		file := load_file(p, path)
		if file == nil {
			return // reported later
		}
		files[path], package_paths[i] = file.src, path
		collect(&g, path, file, is_library = false)
	}
	libraries: [dynamic]string // paths of files with generic procedures which the package uses
	defer p.generics = g.declarations

	for _ in 0 ..< MAX_INSTANTIATION_ROUNDS {
		for entity in p.semantics.entities {
			if entity.kind == .Constant && 0 <= entity.file && entity.file < len(p.semantics.exported) {
				place := origin_of(p, p.semantics.files[entity.file], entity.offset)
				g.constants[{place.path, place.offset, -1}] = {}
			}
		}

		// Types of instances which were added in the previous round.
		for &entity in p.semantics.entities {
			if !strings.has_prefix(entity.name, GENERATED_PREFIX) || entity.type < 0 {
				continue
			}
			parts := strings.split_n(entity.name[len(GENERATED_PREFIX):], "_", 3)
			instance := g.instances[strconv.parse_int(parts[0], 10) or_else unreachable()]
			if instance.is_complete {
				continue
			}
			type := p.semantics.types[entity.type]
			if entity.kind != .Variable { // the value of a procedure isn't known
				instance.values[parts[2]] = {type, entity.value if entity.kind == .Constant else "?"}
				continue
			}
			type = strings.trim_prefix(type, "^")
			if parts[1] == "value" {
				instance.values[parts[2]] = {type, ""}
				continue
			}
			types := &instance.params if parts[1] == "param" else &instance.results
			types[strconv.parse_int(parts[2], 10) or_else unreachable()] = type
		}
		is_changed := false
		for instance in g.instances {
			if instance.is_complete {
				continue
			}
			instance.is_complete = true
			index := 0
			for field in instance.declaration.lit.type.params.list {
				for name in field.names {
					if poly, is_constant := name.derived_expr.(^ast.Poly_Type); is_constant {
						value := instance.values[poly.type.name]
						instance.params[index] = value.type if value.constant != "" else "typeid"
					}
					index += 1
				}
			}
			b := strings.builder_make()
			can_merge := true
			parameters := find_parameters(&g, instance.declaration)
			for parameter, i in parameters {
				name := parameter.name
				value := instance.values[name]
				text := value.type if value.constant == "" || value.constant == "?" else value.constant
				fmt.sbprintf(&b, "%s%s = %s", ", " if i > 0 else "", name, text)
				// Others can be shortened or rounded.
				_, is_integer := strconv.parse_i128(value.constant)
				is_exact := value.constant == "" || is_integer || value.constant == "true" || value.constant == "false"
				can_merge &&= is_exact
			}
			if instance.outer >= 0 {
				fmt.sbprintf(&b, ", %s", g.instances[instance.outer].text)
			}
			instance.text = strings.to_string(b)
			for other in g.instances[:instance.id] if can_merge else nil {
				is_same := other.id not_in g.merged && other.declaration == instance.declaration && other.outer == instance.outer
				// A distinct version of `List(int)` has the same `T`.
				is_same &&= slice.equal(other.params, instance.params) && slice.equal(other.results, instance.results)
				for parameter in parameters {
					is_same &&= other.values[parameter.name] == instance.values[parameter.name]
				}
				if is_same {
					g.merged[instance.id] = other.id
					other.is_shared, is_changed = true, true
					break
				}
			}
		}

		for &exported in p.semantics.exported {
			path := p.semantics.files[exported.file]
			for i := 0; i < len(exported.uses); i += 2 {
				entity := &p.semantics.entities[exported.uses[i + 1]]
				use := origin_of(p, path, int(exported.uses[i]))
				if entity.kind != .Procedure || entity.file < 0 || {use.path, use.offset, -1} not_in g.bodies {
					continue
				}
				if library := p.semantics.files[entity.file]; library not_in files {
					// Generic procedures of `base:runtime` are builtin.
					directory := library_directory(p, library)
					is_used := directory != "" && directory != "base/runtime" && entity.type >= 0
					is_used &&= strings.contains(p.semantics.types[entity.type], "$")
					file := load_file(p, library) if is_used else nil
					if file == nil {
						continue
					}
					files[library] = file.src
					append(&libraries, library)
					collect(&g, library, file, is_library = true)
				}
				target := origin_of(p, p.semantics.files[entity.file], entity.offset)
				declaration, is_generic := g.declarations[{target.path, target.offset, -1}]
				body, can_replace := g.bodies[{use.path, use.offset, -1}]
				if !is_generic || !can_replace || use in g.uses || use.instance in g.merged {
					continue
				}
				if body != (g.instances[use.instance].declaration.lit if use.instance >= 0 else nil) {
					continue // it's in the original generic procedure
				}
				instance := new_clone(Instance{id = len(g.instances), declaration = declaration, outer = target.instance})
				counts: [2]int
				for fields, j in ([]^ast.Field_List{declaration.lit.type.params, declaration.lit.type.results}) {
					for field in fields.list if fields != nil else nil {
						counts[j] += max(len(field.names), 1)
					}
				}
				instance.params, instance.results = make([]string, counts[0]), make([]string, counts[1])
				append(&g.instances, instance)
				g.uses[use] = instance.id
				is_changed = true
			}
		}
		if !is_changed {
			break
		}

		generated := make(map[string]^Generated_File)
		overlay: tool_format.Overlay
		is_written := true
		temporary: [dynamic]string
		for path, src in files {
			w := Writer{g = &g, path = path, src = src}
			write_source(&w, 0, len(src), -1)
			generated[path] = new_clone(Generated_File{src, strings.to_string(w.text), w.segments[:]})
			file, err := os.create_temp_file("", "odin-prove-*.odin")
			if err != nil {
				is_written = false
				break
			}
			_, write_err := os.write_string(file, strings.to_string(w.text))
			is_written &&= write_err == nil
			name := strings.clone(os.name(file))
			os.close(file)
			append(&temporary, name)
			overlay.replace[path] = name
		}
		semantics: tool_format.Semantics
		ok := false
		if data, err := json.marshal(overlay); err == nil && is_written {
			if file, create_err := os.create_temp_file("", "odin-prove-*.json"); create_err == nil {
				_, write_err := os.write(file, data)
				name := strings.clone(os.name(file))
				os.close(file)
				append(&temporary, name)
				if write_err == nil {
					semantics, ok = export_semantics(p, name, slice.concatenate([][]string{package_paths, libraries[:]}))
				}
			}
		}
		for name in temporary {
			os.remove(name)
		}
		if !ok {
			break // the last source code which the compiler accepted is used
		}
		p.semantics, p.generated = semantics, generated
	}
	if len(p.generated) == 0 {
		return
	}

	// The rest works with the new source code.
	clear(&p.files)
	clear(&p.packages)
	types := slice.clone_to_dynamic(p.semantics.types)
	for &entity, index in p.semantics.entities {
		if entity.file < 0 || entity.file >= len(p.semantics.exported) {
			continue
		}
		origin := origin_of(p, p.semantics.files[entity.file], entity.offset)
		if origin.instance < 0 {
			continue
		}
		instance := g.instances[origin.instance]
		lit := instance.declaration.lit
		if entity.kind == .Procedure && origin.offset == instance.declaration.name.pos.offset {
			entity.name = instance.declaration.name.name
			if instance.is_complete && len(instance.values) > 0 { // the compiler doesn't check bodies of disabled ones
				p.instances[index] = instance
			}
			continue
		}
		if origin.offset < lit.pos.offset || origin.offset >= lit.body.pos.offset {
			continue
		}
		for fields, i in ([]^ast.Field_List{lit.type.params, lit.type.results}) {
			position := 0
			for field in fields.list if fields != nil else nil {
				for name in field.names {
					if name.pos.offset == origin.offset && instance.is_complete {
						entity.type = len(types)
						append(&types, instance.params[position] if i == 0 else instance.results[position])
					}
					position += 1
				}
			}
		}
		if value, found := instance.values[entity.name]; found && (entity.kind == .Type || entity.kind == .Constant) {
			if value.constant == "" {
				p.type_params[index] = value.type
			} else if entity.kind == .Constant {
				entity.type = len(types)
				append(&types, value.type)
				entity.value = value.constant
			}
		}
	}
	p.semantics.types = types[:]

	// Without library files the export has only entities which the package uses. Names of other types would be ambiguous.
	if len(libraries) > 0 {
		is_used := make([]bool, len(p.semantics.entities))
		for exported in p.semantics.exported[:exported_count] {
			for idents in ([][]i32{exported.definitions, exported.uses}) {
				for i := 1; i < len(idents); i += 2 {
					is_used[idents[i]] = true
				}
			}
		}
		for &entity, i in p.semantics.entities {
			if !is_used[i] && (entity.file < 0 || entity.file >= exported_count) {
				entity.type = -1
			}
		}
		p.semantics.exported = p.semantics.exported[:exported_count]
	}
}
