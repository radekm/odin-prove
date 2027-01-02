package odin_prove

import "core:os"
import "core:path/filepath"
import "core:strings"
import "core:testing"

// Each directory in `tests` is a package. In all files inside `// ERROR: text` and `// UNPROVED: text` mark
// lines of all expected diagnostics, `text` must be a part of the message. Packages with names ending in `_check_nil` are checked with `-check-nil`.
// The directory `contracts` in a package is passed to `-contracts`.
@(test)
test_cases :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	packages, err := os.read_all_directory_by_path(#directory + "/../tests", context.allocator)
	testing.expect(t, err == nil && len(packages) > 0, "no test cases found")

	for pkg in packages {
		contracts := strings.concatenate({pkg.fullpath, "/contracts"})
		if !os.is_dir(contracts) {
			contracts = ""
		}
		p, ok := check(pkg.fullpath, {}, strings.has_suffix(pkg.name, "_check_nil"), contracts)
		if !testing.expectf(t, ok, "%s: check did not run", pkg.name) {
			continue
		}
		found := make([]bool, len(p.diagnostics))
		walker := os.walker_create(pkg.fullpath)
		for entry in os.walker_walk(&walker) {
			if entry.type == .Directory {
				continue
			}
			src, read_err := os.read_entire_file(entry.fullpath, context.allocator)
			testing.expect(t, read_err == nil)
			for line, i in strings.split_lines(string(src)) {
				markers := [Diagnostic_Kind]string{.Error = "// ERROR: ", .Unproved = "// UNPROVED: "}
				for marker, kind in markers {
					start := strings.index(line, marker)
					if start < 0 {
						continue
					}
					expected := line[start + len(marker):]
					if end := strings.index(expected, " // "); end >= 0 {
						expected = expected[:end]
					}
					is_found := false
					for d, j in p.diagnostics {
						is_here := d.pos.line == i + 1 && d.pos.file == entry.fullpath
						text := strings.concatenate({"with ", d.instance.text, ": ", d.text}) if d.instance != nil else d.text
						if is_here && d.kind == kind && strings.contains(text, expected) {
							found[j], is_found = true, true
						}
					}
					testing.expectf(t, is_found, "%s/%s(%d): missing %v: %s", pkg.name, entry.name, i + 1, kind, expected)
				}
			}
		}
		_, walk_err := os.walker_error(&walker)
		testing.expect(t, walk_err == nil)
		for d, i in p.diagnostics {
			testing.expectf(t, found[i], "%s/%s(%d:%d): unexpected %v: %s", pkg.name, filepath.base(d.pos.file), d.pos.line,
			                d.pos.column, d.kind, d.text)
		}
	}
}

@(test)
test_summary :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	expect_summary :: proc(t: ^testing.T, name, expected: string) {
		p, ok := check(strings.concatenate({#directory + "/../tests/", name}), {})
		testing.expect(t, ok)
		testing.expect_value(t, summarize(p), expected)
	}
	expect_summary(t, "linked_list", "2 of 2 procedures proved\n")
	expect_summary(t, "scratch_arena", "1 of 1 procedures proved\ntrusted: strings.clone, strings.concatenate\n")
	expect_summary(t, "summary",
	               "1 of 4 procedures proved\nnot proved: outer.inner, unsupported, wrong\ntrusted: never_called\n")
	expect_summary(t, "generic",
	               "22 of 22 procedures proved\ngeneric and never called, so not verified: never_called, never_called.nested\n")
	expect_summary(t, "generic_structures", "21 of 21 procedures proved\n")
	expect_summary(t, "attributes_errors", `12 of 19 procedures proved
not proved: body, call_removed, constants, deferred, deferred_call, generic_caller, names
generic and never called, so not verified: generic, generic_type, generic_type.inner
`)
	expect_summary(t, "endless_predicates", "0 of 1 procedures proved\nnot proved: look\n") // nothing is verified
}

@(test)
test_disabled_asserts :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	p, ok := check(#directory + "/../tests/asserts", {"-disable-assert"})
	testing.expect(t, ok)
	testing.expect_value(t, summarize(p), `3 of 10 procedures proved
not proved: check_pointer, get, get_contextless, get_named, in_loop, index, unreachable_place
trusted: runtime.bounds_check_error_loc
`)
}

@(test)
test_disabled_procedures :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	directory :: #directory + "/../tests/attributes"
	for flag in ([]string{"-disable-assert", "--disable-assert"}) {
		p, ok := check(directory, {flag}, contracts = directory + "/contracts")
		testing.expect(t, ok)
		testing.expect_value(t, summarize(p), "7 of 9 procedures proved\nnot proved: use_check, use_library\n")
	}
	p, ok := check(directory, {"-define:DEBUG=false"}, contracts = directory + "/contracts")
	testing.expect(t, ok)
	testing.expect_value(t, summarize(p), "8 of 9 procedures proved\nnot proved: use\ntrusted: log.assert\n")
}

@(test)
test_refused_flags :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	for flag in ([]string{"-no-bounds-check", "--no-bounds-check", "-internal-by-reference", "--internal-by-reference"}) {
		_, ok := check(#directory + "/../tests/asserts", {flag})
		testing.expect(t, !ok, flag)
	}
	p, ok := check(#directory + "/../tests/asserts", {"--disable-assert"})
	testing.expect(t, ok)
	testing.expect(t, strings.contains(summarize(p), "\nnot proved: check_pointer, get,"))
}

@(test)
test_examples :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	expect_example :: proc(t: ^testing.T, name, expected: string) {
		p, ok := check(strings.concatenate({#directory + "/../examples/", name}), {})
		testing.expect(t, ok)
		for d in p.diagnostics {
			testing.expectf(t, d.kind == .Unproved, "%s(%d:%d): %s", d.pos.file, d.pos.line, d.pos.column, d.text)
		}
		testing.expect_value(t, summarize(p), expected)
	}
	expect_example(t, "intrusive_list", `15 of 15 procedures proved
trusted: remove_by_proc, remove_by_proc_contextless
generic and never called, so not verified: iterate_next, iterate_prev, iterator_from_node, iterator_head, iterator_tail
`)
	expect_example(t, "small_array", `20 of 20 procedures proved
trusted: pop_front, pop_front_safe, push_front, resize, runtime.bounds_check_error_loc
`)
	expect_example(t, "slashpath", `17 of 17 procedures proved
trusted: strings.clone, strings.contains, strings.join, strings.last_index, strings.split, utf8.decode_rune_in_string
`)
	expect_example(t, "text_match", `38 of 38 procedures proved
trusted: gsub_with, matcher_capture, matcher_match, runtime.bounds_check_error_loc, strings.builder_make_len_cap, strings.clone, strings.index_byte, strings.to_string, strings.write_byte, strings.write_rune, strings.write_string, unicode.is_control, unicode.is_digit, unicode.is_graphic, unicode.is_letter, unicode.is_lower, unicode.is_punct, unicode.is_space, unicode.is_upper, unicode.to_lower, unicode.to_upper, utf8.decode_rune_in_string
`)
}

@(test)
test_trace :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	directory :: #directory + "/../tests/linked_list"
	// They must be allocated now, because the verifier writes to them with another allocator.
	output, queries, only_queries := strings.builder_make(), strings.builder_make(), strings.builder_make()
	_, ok := check(directory, {}, trace_options = {"push", strings.to_writer(&output), strings.to_writer(&queries)})
	testing.expect(t, ok)
	testing.expect_value(t, strings.to_string(output), #load("../tests/linked_list/push.trace", string))

	_, ok = check(directory, {}, trace_options = {"push", {}, strings.to_writer(&only_queries)})
	testing.expect(t, ok)
	testing.expect_value(t, strings.to_string(only_queries), strings.to_string(queries))
	testing.expect(t, strings.contains(strings.to_string(queries), `
; push: 14:2 n.next = first
; prove n == nil: no
(push)
(assert t`))
	answer_count := strings.count(strings.to_string(queries), "\n; prove ")
	testing.expect(t, answer_count > 0)
	testing.expect_value(t, strings.count(strings.to_string(queries), "(check-sat)"), answer_count)
}
