/*
Verifies that Odin programs access only live memory and never free it twice or with a wrong allocator.

Contracts and invariants are in `.proof` files next to the code.
*/
package odin_prove

import "core:fmt"
import "core:mem/virtual"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import tool_format "core:odin/tool-format"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strings"

USAGE :: `Usage: odin-prove <package directory> [-check-nil] [-contracts:<directory>] [-trace:<procedure>] [-trace-z3:<file>] [odin check flags]

	-check-nil              refuse accesses through pointers which may be nil
	-contracts:<directory>  contracts of library procedures, those of core:strings are in core/strings.proof there
	-trace:<procedure>      print the course of its proof, the name is the same as in .proof files
	-trace-z3:<file>        write queries for Z3 to the file, all of them or only those of the traced procedure

Exit codes:
	0  everything is proved
	1  errors found
	2  no errors, but the result relies on something unproved
	3  the check could not run`

LIBRARY_PROOFS := []struct {
	directory: string, // relative to `odin root`
	text:      string,
} {
	{"base/runtime", #load("../contracts/base/runtime.proof", string)},
	{"core/slice", #load("../contracts/core/slice.proof", string)},
	{"core/strings", #load("../contracts/core/strings.proof", string)},
	{"core/unicode", #load("../contracts/core/unicode.proof", string)},
	{"core/unicode/utf8", #load("../contracts/core/unicode/utf8.proof", string)},
}

Diagnostic_Kind :: enum {
	Error,
	Unproved,
}

Diagnostic :: struct {
	kind:     Diagnostic_Kind,
	pos:      tokenizer.Pos,
	text:     string,
	instance: ^Instance, // the one with the error, nil outside of generic procedures
}

Program :: struct {
	check_nil:       bool, // every accessed pointer must be proved not to be `nil`
	trace:           Trace_Options,
	directory:       string, // the checked package
	flags:           []string, // for `odin check`
	semantics:       tool_format.Semantics,
	exported:        map[string]^tool_format.Exported_File, // by full path, only files of the checked package
	files:           map[string]^ast.File, // by full path, filled lazily
	odin_root:       string,
	types:           map[string]string, // definitions by names, empty when ambiguous
	type_entities:   map[string]int, // the first entity of that name
	type_names:      map[^ast.Expr]string, // names in `types` by values of declarations
	generic_types:   map[string]struct{}, // names of generic structures
	type_instances:  map[string]^ast.Expr, // values of declarations by names in `types` like `List(int)`
	undefined_types: [dynamic]Declaration, // those which aren't exported, see `complete_types`
	packages:        map[string]map[string]Declaration, // constants by directories, empty when ambiguous, filled lazily
	globals:         map[int]struct{}, // entities of supported global variables
	changed_globals: map[int]struct{}, // those of them which something in the package may change
	contracts:       string, // directory with contracts of library procedures, empty when there is none
	library_proofs:  map[string]^Proofs, // by directory relative to `odin_root`, filled lazily
	procs:           [dynamic]^Procedure, // of the checked package
	callees:         map[int]^Procedure, // by entity, contains `procs` too, nil when the contract is wrong
	diagnostics:     [dynamic]Diagnostic,

	generics:        map[Source_Place]Generic_Declaration, // those of the checked package by names in the original source code
	generated:       map[string]^Generated_File, // by full path, empty when no generic procedure is called
	instances:       map[int]^Instance, // by entity
	type_params:     map[int]string, // types for `$T` in instances by entity
	instance:        ^Instance, // the one being verified or bound, nil outside of generic procedures
	unused:          [dynamic]string, // generic procedures which are never called, and those nested in them
}

main :: proc() {
	arena: virtual.Arena
	if virtual.arena_init_growing(&arena) != nil {
		os.exit(3)
	}
	context.allocator = virtual.arena_allocator(&arena)

	target := ""
	check_nil := false
	contracts := ""
	trace_options: Trace_Options
	flags: [dynamic]string
	for arg in os.args[1:] {
		if arg == "-check-nil" {
			check_nil = true
		} else if strings.has_prefix(arg, "-contracts:") {
			contracts = arg[len("-contracts:"):]
			if !os.is_dir(contracts) {
				fmt.eprintfln("%s isn't a directory", contracts)
				os.exit(3)
			}
		} else if strings.has_prefix(arg, "-trace:") {
			trace_options.procedure = arg[len("-trace:"):]
			trace_options.output = os.to_stream(os.stdout)
		} else if strings.has_prefix(arg, "-trace-z3:") {
			path := arg[len("-trace-z3:"):]
			file, err := os.create(path)
			if err != nil {
				fmt.eprintfln("Cannot create %s: %v", path, err)
				os.exit(3)
			}
			trace_options.queries = os.to_stream(file)
		} else if strings.has_prefix(arg, "-") {
			append(&flags, arg)
		} else if target == "" {
			target = arg
		} else {
			target = ""
			break
		}
	}
	if target == "" {
		fmt.eprintln(USAGE)
		os.exit(3)
	}

	program, ok := check(target, flags[:], check_nil, contracts, trace_options)
	if !ok {
		os.exit(3)
	}
	counts: [Diagnostic_Kind]int
	for d in program.diagnostics {
		counts[d.kind] += 1
		instance := strings.concatenate({"with ", d.instance.text, ": "}) if d.instance != nil else ""
		fmt.printfln("%s(%d:%d) %v: %s%s", d.pos.file, d.pos.line, d.pos.column, d.kind, instance, d.text)
	}
	fmt.printfln("%d errors, %d unproved", counts[.Error], counts[.Unproved])
	fmt.print(summarize(program))
	if counts[.Error] > 0 {
		os.exit(1)
	}
	if counts[.Unproved] > 0 {
		os.exit(2)
	}
}

// Lists procedures which the result relies on, although they aren't proved.
summarize :: proc(p: ^Program) -> string {
	// Instances of one procedure are counted together, it's proved only when all of them are.
	is_proved: map[Source_Place]bool
	not_proved, trusted: [dynamic]string
	for procedure in p.procs {
		if procedure.proof != nil && procedure.proof.trusted {
			if !slice.contains(trusted[:], procedure.name) {
				append(&trusted, procedure.name)
			}
		} else if procedure.failed {
			if is_proved[procedure.origin] or_else true {
				append(&not_proved, procedure.name)
			}
			is_proved[procedure.origin] = false
		} else if procedure.lit.body != nil && procedure.origin not_in is_proved {
			is_proved[procedure.origin] = true
		}
	}
	total_count := len(is_proved)
	proved_count := total_count - len(not_proved)
	for _, callee in p.callees {
		if callee != nil && callee.builtin == .None && callee.proof != nil && !slice.contains(p.procs[:], callee) &&
		   !slice.contains(trusted[:], callee.name) {
			append(&trusted, callee.name)
		}
	}
	if len(p.procs) + len(p.unused) == 0 {
		return "" // there are none, or proofs can't be parsed
	}
	b := strings.builder_make()
	fmt.sbprintfln(&b, "%d of %d procedures proved", proved_count, total_count)
	if len(not_proved) > 0 {
		slice.sort(not_proved[:])
		fmt.sbprintfln(&b, "not proved: %s", strings.join(not_proved[:], ", "))
	}
	if len(trusted) > 0 {
		slice.sort(trusted[:])
		fmt.sbprintfln(&b, "trusted: %s", strings.join(trusted[:], ", "))
	}
	if len(p.unused) > 0 {
		unused := slice.clone(p.unused[:])
		slice.sort(unused)
		fmt.sbprintfln(&b, "generic and never called, so not verified: %s", strings.join(unused, ", "))
	}
	return strings.to_string(b)
}

report :: proc(p: ^Program, kind: Diagnostic_Kind, pos: tokenizer.Pos, format: string, args: ..any) {
	diagnostic := Diagnostic{kind, original_pos(p, pos), fmt.aprintf(format, ..args), p.instance if kind == .Error else nil}
	if p.instance != nil { // others can have the same problem
		for d in p.diagnostics {
			if d.kind == kind && d.pos == diagnostic.pos && d.text == diagnostic.text {
				return
			}
		}
	}
	append(&p.diagnostics, diagnostic)
}

run_odin :: proc(command: []string, is_quiet := false) -> (stdout: string, ok: bool) {
	state, out, err_out, err := os.process_exec({command = command}, context.allocator)
	if err != nil {
		fmt.eprintfln("Cannot run odin: %v", err)
		return "", false
	}
	if !state.success || state.exit_code != 0 {
		if !is_quiet {
			fmt.eprint(string(out))
			fmt.eprint(string(err_out))
		}
		return "", false
	}
	return string(out), true
}

// With `overlay` it prints no errors of the compiler, because they would be about the generated source code. Without `files`
// it exports all files of the checked package, otherwise the exported files are in the same order as `files`.
export_semantics :: proc(p: ^Program, overlay := "", files: []string = nil) -> (semantics: tool_format.Semantics, ok: bool) {
	semantics_file, temp_err := os.create_temp_file("", "odin-prove-*.cbor")
	if temp_err != nil {
		fmt.eprintfln("Cannot create a temporary file: %v", temp_err)
		return
	}
	semantics_path := strings.clone(os.name(semantics_file))
	os.close(semantics_file)
	defer os.remove(semantics_path)

	command: [dynamic]string
	append(&command, "odin", "check", p.directory, "-no-entry-point", "-export-semantics:cbor")
	append(&command, strings.concatenate({"-export-semantics-file:", semantics_path}))
	for flag in p.flags {
		is_about_style := strings.has_prefix(flag, "-vet") || flag == "-strict-style" || flag == "-warnings-as-errors"
		if overlay == "" || !is_about_style {
			append(&command, flag)
		}
	}
	if overlay != "" {
		append(&command, strings.concatenate({"-overlay:", overlay}))
	}
	for file in files {
		append(&command, strings.concatenate({"-export-semantics-for:", file}))
	}
	run_odin(command[:], is_quiet = overlay != "") or_return

	data, read_err := os.read_entire_file(semantics_path, context.allocator)
	if read_err != nil {
		fmt.eprintfln("Cannot read %s: %v", semantics_path, read_err)
		return
	}
	if err := tool_format.unmarshal_semantics(data, &semantics); err != nil {
		fmt.eprintfln("Cannot decode the output of `odin check -export-semantics`: %v", err)
		return
	}
	if len(files) > 0 { // the compiler sorts them by paths
		order := make([]int, len(semantics.files)) // new indices by old ones
		for &index, i in order {
			index = i
		}
		paths, exported := slice.clone(semantics.files), slice.clone(semantics.exported)
		for file in semantics.exported {
			index := slice.linear_search(files, semantics.files[file.file]) or_return
			order[file.file] = index
			paths[index], exported[index] = semantics.files[file.file], file
			exported[index].file = index
		}
		semantics.files, semantics.exported = paths, exported
		for &entity in semantics.entities {
			if entity.file >= 0 {
				entity.file = order[entity.file]
			}
		}
	}
	for &type in semantics.types {
		type = shorten_type(type)
	}
	for &entity in semantics.entities {
		if entity.kind == .Type {
			entity.name = shorten_type(entity.name)
		}
	}
	return semantics, true
}

// Everything is allocated with `context.allocator` and never freed. Prints why when it fails.
check :: proc(
	target: string, flags: []string, check_nil := false, contracts := "", trace_options := Trace_Options{},
) -> (p: ^Program, ok: bool) {
	// Before dev-2026-12a larger structures were passed by reference, so the callee could change or free its parameter.
	// The version is written as `odin version dev-2026-12-nightly:0cb00f8`, only the hash differs from dev-2026-12.
	version := strings.trim_space(run_odin({"odin", "version"}) or_return)
	date := version[max(strings.index(version, "dev-"), 0):]
	if date < "dev-2026-12" || date >= "dev-3" || strings.contains(date, "709b1cf") {
		fmt.eprintfln("%s is too old, dev-2026-12a is needed", version)
		return nil, false
	}
	normalized := slice.clone(flags)
	for &flag in normalized { // the compiler accepts `--flag` too
		flag = flag[1:] if strings.has_prefix(flag, "--") else flag
	}
	if slice.contains(normalized, "-internal-by-reference") {
		fmt.eprintln("-internal-by-reference isn't supported, parameters must be passed by value")
		return nil, false
	}
	if slice.contains(normalized, "-no-bounds-check") {
		fmt.eprintln("-no-bounds-check isn't supported, the program must end when an index is out of bounds")
		return nil, false
	}

	p = new(Program)
	p.check_nil, p.contracts, p.trace = check_nil, contracts, trace_options
	p.odin_root = strings.trim_right(strings.trim_space(run_odin({"odin", "root"}) or_return), "/\\")

	directory, path_err := os.get_absolute_path(target, context.allocator)
	if path_err != nil || !os.is_dir(directory) {
		fmt.eprintfln("%s isn't a directory", target)
		return nil, false
	}

	p.directory, p.flags = directory, normalized
	p.semantics = export_semantics(p) or_return
	if len(p.semantics.exported) == 0 {
		fmt.eprintfln("Semantics of %s weren't exported", target)
		return nil, false
	}
	instantiate(p)
	// Instances of generic structures are exported without their declarations. Both are at the same place where they are used.
	for exported in p.semantics.exported {
		for i := 0; i < len(exported.uses); i += 2 {
			instance := &p.semantics.entities[exported.uses[i + 1]]
			if instance.kind != .Type || instance.file >= 0 || !strings.contains(instance.name, "(") {
				continue
			}
			for use in tool_format.find_idents(exported.uses, int(exported.uses[i])) {
				if other := p.semantics.entities[use.entity]; other.file >= 0 {
					instance.file, instance.offset = other.file, other.offset
				}
			}
		}
	}
	for _, i in p.semantics.entities {
		add_type(p, i)
	}
	// Only types named by the program are exported, but `context.allocator` and `new` have these. If the program has its
	// own type of the same name, it can't be told apart.
	if p.types["Allocator"] != ALLOCATOR_DEFINITION {
		p.types["Allocator"] = "" if "Allocator" in p.types else ALLOCATOR_DEFINITION
	}
	if p.types["Allocator_Error"] != ALLOCATOR_ERROR_DEFINITION {
		p.types["Allocator_Error"] = "" if "Allocator_Error" in p.types else ALLOCATOR_ERROR_DEFINITION
	}
	for &exported in p.semantics.exported {
		p.exported[p.semantics.files[exported.file]] = &exported
	}
	complete_types(p)

	proofs := new(Proofs)
	entries, entries_err := os.read_all_directory_by_path(directory, context.allocator)
	if entries_err != nil {
		fmt.eprintfln("Cannot read %s: %v", directory, entries_err)
		return nil, false
	}
	slice.sort_by(entries, proc(a, b: os.File_Info) -> bool {return a.name < b.name})
	is_parsed := true
	for entry in entries {
		if filepath.ext(entry.name) != ".proof" {
			continue
		}
		text, err := os.read_entire_file(entry.fullpath, context.allocator)
		if err != nil {
			fmt.eprintfln("Cannot read %s: %v", entry.fullpath, err)
			return nil, false
		}
		is_parsed &= parse_proofs(p, proofs, entry.fullpath, string(text))
	}
	if !is_parsed {
		return p, true // other errors would mostly follow from missing proofs
	}

	for &exported in p.semantics.exported {
		path := p.semantics.files[exported.file]
		file := load_file(p, path)
		if file == nil {
			fmt.eprintfln("Cannot parse %s", path)
			return nil, false
		}

		Collector :: struct {
			p:        ^Program,
			file:     ^ast.File,
			exported: ^tool_format.Exported_File,
			outer:    string, // name of the procedure being visited
			known:    map[^ast.Proc_Lit]struct{}, // those with a name
			foreign_end: int, // offset where the last `foreign` block ends
			is_unused:   bool, // it's in a generic procedure which is never called
		}
		collector := Collector{p, file, &exported, "", nil, 0, false}
		visitor := ast.Visitor {
			visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
				if node == nil {
					return nil
				}
				c := (^Collector)(v.data)
				inactive := c.exported.inactive
				for i := 0; i + 1 < len(inactive); i += 2 {
					if int(inactive[i]) <= node.pos.offset && node.pos.offset < int(inactive[i + 1]) {
						return nil
					}
				}
				#partial switch n in node.derived {
				case ^ast.Proc_Lit:
					if n not_in c.known {
						if c.is_unused {
							return nil
						}
						report(c.p, .Error, n.pos, "procedure without a name isn't supported yet")
						return nil
					}

				case ^ast.Foreign_Block_Decl:
					c.foreign_end = n.end.offset

				case ^ast.Value_Decl:
					if n.is_mutable && c.outer == "" {
						// Their values can contain only pointers to memory which is never freed.
						Checker :: struct {
							using c:  ^Collector,
							is_valid: bool,
						}
						checker := Checker{c, !n.is_using && n.pos.offset >= c.foreign_end}
						for attribute in n.attributes {
							for elem in attribute.elems {
								ident, is_ident := elem.derived_expr.(^ast.Ident)
								checker.is_valid &&= is_ident && (ident.name == "private" || ident.name == "rodata")
							}
						}
						for value in n.values {
							visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
								if node == nil {
									return nil
								}
								checker := (^Checker)(v.data)
								#partial switch n in node.derived {
								case ^ast.Call_Expr:
									// Only conversions of numbers, `len`, `min` and `max` are harmless.
									entity, name := called_entity(checker.p, checker.file, n)
									kind := checker.p.semantics.entities[entity].kind if entity >= 0 else .Invalid
									_, type_kind := resolve_type(checker.p, name)
									is_conversion := kind == .Type && type_kind in NUMBER_KINDS
									if !is_conversion && (kind != .Builtin || name != "len" && name != "min" && name != "max") {
										report(checker.p, .Error, n.pos, "call in a value of a global variable isn't supported yet")
										checker.is_valid = false
									}
								case ^ast.Type_Cast, ^ast.Auto_Cast: // the memory could have another type
									report(checker.p, .Error, node.pos, "`cast` in a value of a global variable isn't supported yet")
									checker.is_valid = false
								case ^ast.Ident:
									entity := find_entity(checker.p, checker.file, n.pos.offset)
									if entity >= 0 && checker.p.semantics.entities[entity].kind == .Variable {
										path := checker.p.semantics.files[checker.p.semantics.entities[entity].file]
										checker.is_valid &&= filepath.dir(path) == filepath.dir(checker.file.fullpath)
									}
								}
								return v
							}
							ast.walk(&ast.Visitor{visit, &checker}, value)
						}
						for name in n.names {
							entity := find_entity(c.p, c.file, name.pos.offset, is_definition = true)
							if checker.is_valid && entity >= 0 {
								c.p.globals[entity] = {}
							}
						}
						return v
					}
					if n.is_mutable || len(n.names) != 1 || len(n.values) != 1 {
						return v
					}
					lit := n.values[0].derived_expr.(^ast.Proc_Lit) or_else nil
					ident := n.names[0].derived_expr.(^ast.Ident) or_else nil
					if lit == nil || ident == nil {
						return v
					}
					c.known[lit] = {}
					entity := find_entity(c.p, c.file, ident.pos.offset, is_definition = true)
					origin := origin_of(c.p, c.file.fullpath, ident.pos.offset)
					instance := c.p.instances[entity]
					name := c.p.semantics.entities[entity].name if entity >= 0 else ident.name // without the number of the instance
					if c.outer != "" {
						name = strings.concatenate({c.outer, ".", name})
					}
					if c.is_unused || is_generic(lit) && instance == nil {
						declaration := c.p.generics[{origin.path, origin.offset, -1}]
						for _, other in c.p.instances {
							if other.declaration == declaration {
								return nil
							}
						}
						if !slice.contains(c.p.unused[:], name) {
							append(&c.p.unused, name)
						}
						outer, was_unused := c.outer, c.is_unused
						c.outer, c.is_unused = name, true
						ast.walk(v, lit.body)
						c.outer, c.is_unused = outer, was_unused
						return nil
					}
					procedure: ^Procedure
					if entity >= 0 {
						procedure, _ = make_procedure(c.p, name, entity, c.file, lit)
					}
					if procedure == nil {
						report(c.p, .Error, ident.pos, "the declaration of `%s` isn't supported yet", name)
						return nil
					}
					procedure.origin = {origin.path, origin.offset, -1}
					if origin.instance >= 0 {
						for _, other in c.p.instances {
							if other.id == origin.instance {
								procedure.instance = other
							}
						}
					}
					append(&c.p.procs, procedure)
					c.p.callees[entity] = procedure

					if lit.body != nil {
						outer := c.outer
						c.outer = name
						ast.walk(v, lit.body)
						c.outer = outer
					}
					return nil
				}
				return v
			},
			data = &collector,
		}
		for decl in file.decls {
			ast.walk(&visitor, decl)
		}
	}

	find_changed_globals(p)

	// All contracts are needed before the first call is bound.
	are_contracts_bound := bind_predicates(p, proofs)
	bound_proofs: map[string]Source_Place // declarations by names
	defer p.instance = nil
	for procedure in p.procs {
		proof := proofs.procs[procedure.name]
		if proof == nil {
			continue
		}
		p.instance = procedure.instance
		if (bound_proofs[procedure.name] or_else procedure.origin) != procedure.origin {
			report(p, .Error, proof.pos, "there are several procedures `%s`", procedure.name)
			procedure.failed = true
			continue
		}
		bound_proofs[procedure.name] = procedure.origin
		if procedure.instance != nil { // types are different in each of them
			proof = clone_proof(proof)
		}
		procedure.proof = proof
		procedure.failed = !bind_contracts(p, procedure, proofs)
		are_contracts_bound &&= !procedure.failed
		if proof.trusted {
			report(p, .Unproved, proof.pos, "the contract of `%s` is trusted", procedure.name)
			if len(proof.loops) > 0 {
				report(p, .Error, proof.loops[0].pos, "`trusted proc` can't have invariants, its body isn't verified")
			}
		} else if procedure.lit.body == nil {
			report(p, .Error, proof.pos, "`%s` has no body, it can only be a `trusted proc`", procedure.name)
			procedure.failed = true
		}

		for contract in proof.contracts {
			if is_entry_point(p, procedure) && contract.kind != .Ensures {
				report(p, .Error, contract.pos, "`%s` can't have requirements, nobody would check them", procedure.name)
				procedure.failed = true
			}
		}
	}
	p.instance = nil
	for name, proof in proofs.procs {
		if name not_in bound_proofs && !slice.contains(p.unused[:], name) {
			report(p, .Error, proof.pos, "procedure `%s` doesn't exist in the package", name)
		}
	}

	for procedure in p.procs {
		if procedure.lit.body != nil && (procedure.proof == nil || !procedure.proof.trusted) {
			p.instance = procedure.instance
			bind_proc(p, procedure, proofs)
		}
	}
	p.instance = nil
	if p.trace.procedure != "" {
		is_found := false
		for procedure in p.procs {
			if procedure.name != p.trace.procedure {
				continue
			}
			is_found = true
			is_skipped := procedure.failed || procedure.lit.body == nil && (procedure.proof == nil || !procedure.proof.trusted)
			if (is_skipped || !are_contracts_bound) && p.trace.output.procedure != nil {
				fmt.wprintfln(p.trace.output, "%s isn't verified, other errors must be fixed first", procedure.name)
			}
		}
		if !is_found {
			fmt.eprintfln("Procedure `%s`, which should be traced, doesn't exist in the package", p.trace.procedure)
			return nil, false
		}
	}
	if are_contracts_bound {
		// Nobody else uses the temporary allocator when an entry point starts, so it can be reset there, and
		// `context.allocator` is a different one. Calls of entry points without a contract were already refused.
		for procedure in p.procs {
			count := len(procedure.params)
			if !is_entry_point(p, procedure) || count == 0 || !is_context(procedure.params[count - 1]) {
				continue
			}
			pos := procedure.lit.pos
			assertions := []Assertion {
				{kind = .Arena, pos = pos, values = {{pos = pos, name = "context.temp_allocator"}}},
				{kind = .In, pos = pos, values = {{pos = pos, name = "nil"}, {pos = pos, name = "context.allocator"}}},
			}
			if procedure.proof == nil {
				procedure.proof = new_clone(Proc_Proof{pos = pos, name = procedure.name})
			}
			contracts := slice.clone_to_dynamic(procedure.proof.contracts)
			names := Names{proofs = proofs, params = procedure.params}
			for assertion in assertions {
				requirement := new_clone(assertion)
				requirement.values = slice.clone(assertion.values)
				bind_assertion(p, &names, requirement)
				append(&contracts, Contract{.Requires, pos, requirement})
			}
			procedure.proof.contracts = contracts[:]
		}
		verify(p) or_return
	} else {
		for procedure in p.procs {
			procedure.failed = true
		}
	}

	slice.stable_sort_by(p.diagnostics[:], proc(a, b: Diagnostic) -> bool {
		return a.pos.file < b.pos.file || a.pos.file == b.pos.file && a.pos.offset < b.pos.offset
	})
	return p, true
}

// Whether something outside of the package calls the procedure when the program or a test starts or ends.
is_entry_point :: proc(p: ^Program, procedure: ^Procedure) -> bool {
	for attribute in p.semantics.entities[procedure.entity].attributes {
		if attribute.name == "init" || attribute.name == "fini" || attribute.name == "test" {
			return true
		}
	}
	return procedure.name == "main"
}

// Returns the directory of the file relative to `odin_root`, empty when it isn't distributed with Odin.
library_directory :: proc(p: ^Program, path: string) -> string {
	directory := filepath.dir(path)
	if !strings.has_prefix(directory, p.odin_root) {
		return ""
	}
	library, _ := strings.replace_all(directory[len(p.odin_root):], "\\", "/")
	return library[1:] if strings.has_prefix(library, "/") else ""
}

// Returns nil when the file can't be parsed.
load_file :: proc(p: ^Program, path: string) -> ^ast.File {
	if file, found := p.files[path]; found {
		return file
	}
	p.files[path] = nil
	src: string
	if generated := p.generated[path]; generated != nil {
		src = generated.text
	} else {
		data, err := os.read_entire_file(path, context.allocator)
		if err != nil {
			return nil
		}
		src = string(data)
	}
	file := ast.new(ast.File, {file = path}, tokenizer.Pos{file = path, offset = len(src)})
	file.fullpath = path
	file.src = src
	odin_parser := parser.default_parser()
	if strings.has_prefix(path, p.odin_root) { // it can use syntax which the parser doesn't know yet
		odin_parser.err, odin_parser.warn = nil, nil
	}
	if !parser.parse_file(&odin_parser, file) || file.syntax_error_count > 0 {
		return nil
	}
	p.files[path] = file
	return file
}
