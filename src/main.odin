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
	{"core/strings", #load("../contracts/core/strings.proof", string)},
	{"core/unicode", #load("../contracts/core/unicode.proof", string)},
	{"core/unicode/utf8", #load("../contracts/core/unicode/utf8.proof", string)},
}

Diagnostic_Kind :: enum {
	Error,
	Unproved,
}

Diagnostic :: struct {
	kind: Diagnostic_Kind,
	pos:  tokenizer.Pos,
	text: string,
}

Program :: struct {
	check_nil:       bool, // every accessed pointer must be proved not to be `nil`
	trace:           Trace_Options,
	semantics:       tool_format.Semantics,
	exported:        map[string]^tool_format.Exported_File, // by full path, only files of the checked package
	files:           map[string]^ast.File, // by full path, filled lazily
	odin_root:       string,
	types:           map[string]string, // definitions by names, empty when ambiguous
	type_entities:   map[string]int, // the first entity of that name
	type_names:      map[^ast.Expr]string, // names in `types` by values of declarations
	undefined_types: [dynamic]Declaration, // those which aren't exported, see `complete_types`
	packages:        map[string]map[string]Declaration, // constants by directories, empty when ambiguous, filled lazily
	globals:         map[int]struct{}, // entities of supported global variables
	changed_globals: map[int]struct{}, // those of them which something in the package may change
	contracts:       string, // directory with contracts of library procedures, empty when there is none
	library_proofs:  map[string]^Proofs, // by directory relative to `odin_root`, filled lazily
	procs:           [dynamic]^Procedure, // of the checked package
	callees:         map[int]^Procedure, // by entity, contains `procs` too, nil when the contract is wrong
	diagnostics:     [dynamic]Diagnostic,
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
		fmt.printfln("%s(%d:%d) %v: %s", d.pos.file, d.pos.line, d.pos.column, d.kind, d.text)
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
	proved_count, total_count := 0, 0
	not_proved, trusted: [dynamic]string
	for procedure in p.procs {
		if procedure.proof != nil && procedure.proof.trusted {
			append(&trusted, procedure.name)
		} else if procedure.failed {
			append(&not_proved, procedure.name)
			total_count += 1
		} else if procedure.lit.body != nil {
			proved_count += 1
			total_count += 1
		}
	}
	for _, callee in p.callees {
		if callee != nil && callee.builtin == .None && callee.proof != nil && !slice.contains(p.procs[:], callee) {
			append(&trusted, callee.name)
		}
	}
	if len(p.procs) == 0 {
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
	return strings.to_string(b)
}

report :: proc(p: ^Program, kind: Diagnostic_Kind, pos: tokenizer.Pos, format: string, args: ..any) {
	append(&p.diagnostics, Diagnostic{kind, pos, fmt.aprintf(format, ..args)})
}

// Everything is allocated with `context.allocator` and never freed. Prints why when it fails.
check :: proc(
	target: string, flags: []string, check_nil := false, contracts := "", trace_options := Trace_Options{},
) -> (p: ^Program, ok: bool) {
	run_odin :: proc(command: []string) -> (stdout: string, ok: bool) {
		state, out, err_out, err := os.process_exec({command = command}, context.allocator)
		if err != nil {
			fmt.eprintfln("Cannot run odin: %v", err)
			return "", false
		}
		if !state.success || state.exit_code != 0 {
			fmt.eprint(string(out))
			fmt.eprint(string(err_out))
			return "", false
		}
		return string(out), true
	}

	// Before dev-2026-12a larger structures were passed by reference, so the callee could change or free its parameter.
	// The version is written as `odin version dev-2026-12-nightly:0cb00f8`, only the hash differs from dev-2026-12.
	version := strings.trim_space(run_odin({"odin", "version"}) or_return)
	date := version[max(strings.index(version, "dev-"), 0):]
	if date < "dev-2026-12" || date >= "dev-3" || strings.contains(date, "709b1cf") {
		fmt.eprintfln("%s is too old, dev-2026-12a is needed", version)
		return nil, false
	}
	if slice.contains(flags, "-internal-by-reference") {
		fmt.eprintln("-internal-by-reference isn't supported, parameters must be passed by value")
		return nil, false
	}
	if slice.contains(flags, "-no-bounds-check") {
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

	semantics_file, temp_err := os.create_temp_file("", "odin-prove-*.cbor")
	if temp_err != nil {
		fmt.eprintfln("Cannot create a temporary file: %v", temp_err)
		return nil, false
	}
	semantics_path := strings.clone(os.name(semantics_file))
	os.close(semantics_file)
	defer os.remove(semantics_path)

	command: [dynamic]string
	append(&command, "odin", "check", directory, "-no-entry-point", "-export-semantics:cbor")
	append(&command, strings.concatenate({"-export-semantics-file:", semantics_path}))
	append(&command, ..flags)
	run_odin(command[:]) or_return

	data, read_err := os.read_entire_file(semantics_path, context.allocator)
	if read_err != nil {
		fmt.eprintfln("Cannot read %s: %v", semantics_path, read_err)
		return nil, false
	}
	if err := tool_format.unmarshal_semantics(data, &p.semantics); err != nil {
		fmt.eprintfln("Cannot decode the output of `odin check -export-semantics`: %v", err)
		return nil, false
	}
	if len(p.semantics.exported) == 0 {
		fmt.eprintfln("Semantics of %s weren't exported", target)
		return nil, false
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
		}
		collector := Collector{p, file, &exported, "", nil, 0}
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
					name := ident.name if c.outer == "" else strings.concatenate({c.outer, ".", ident.name})
					entity := find_entity(c.p, c.file, ident.pos.offset, is_definition = true)
					procedure: ^Procedure
					if entity >= 0 {
						procedure, _ = make_procedure(c.p, name, entity, c.file, lit)
					}
					if procedure == nil {
						report(c.p, .Error, ident.pos, "the declaration of `%s` isn't supported yet", name)
						return nil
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
	bound_proofs: map[string]struct{}
	for procedure in p.procs {
		proof := proofs.procs[procedure.name]
		if proof == nil {
			continue
		}
		if procedure.name in bound_proofs {
			report(p, .Error, proof.pos, "there are several procedures `%s`", procedure.name)
			procedure.failed = true
			continue
		}
		bound_proofs[procedure.name] = {}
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
	for name, proof in proofs.procs {
		if name not_in bound_proofs {
			report(p, .Error, proof.pos, "procedure `%s` doesn't exist in the package", name)
		}
	}

	for procedure in p.procs {
		if procedure.lit.body != nil && (procedure.proof == nil || !procedure.proof.trusted) {
			bind_proc(p, procedure, proofs)
		}
	}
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

// Returns nil when the file can't be parsed.
load_file :: proc(p: ^Program, path: string) -> ^ast.File {
	if file, found := p.files[path]; found {
		return file
	}
	p.files[path] = nil
	src, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return nil
	}
	file := ast.new(ast.File, {file = path}, tokenizer.Pos{file = path, offset = len(src)})
	file.fullpath = path
	file.src = string(src)
	odin_parser := parser.default_parser()
	if !parser.parse_file(&odin_parser, file) || file.syntax_error_count > 0 {
		return nil
	}
	p.files[path] = file
	return file
}
