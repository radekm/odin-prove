package scratch_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

process :: proc(names: []string, out, scratch: Allocator) -> (last: string) {
	for name in names {
		tmp := strings.concatenate({name, "\n"}, scratch) // UNPROVED: the contract of `strings.concatenate` is trusted
		last = strings.clone(tmp, out) // UNPROVED: the contract of `strings.clone` is trusted
		free_all(scratch)
	}
	return
}

bad_keeps_scratch :: proc(names: []string, out, scratch: Allocator) -> (last: string) {
	for name in names { // ERROR: must hold after each iteration, but `last in out` isn't proved
		last = strings.concatenate({name, "\n"}, scratch)
		free_all(scratch)
	}
	return
}

bad_not_copied :: proc(names: []string, out, scratch: Allocator) -> (last: string) {
	for name in names { // ERROR: but `last in out` isn't proved, only `owns last from scratch` is
		last = strings.concatenate({name, "\n"}, scratch)
	}
	return
}

bad_order :: proc(names: []string, out, scratch: Allocator) -> (last: string) {
	for name in names {
		tmp := strings.concatenate({name, "\n"}, scratch)
		free_all(scratch)
		last = strings.clone(tmp, out) // ERROR: `strings.clone` needs live memory in `s`
	}
	return
}

bad_order_in_literal :: proc(name: string, out, scratch: Allocator) {
	tmp := strings.clone(name, scratch)
	free_all(scratch)
	_ = strings.concatenate({name, tmp}, out) // ERROR: but `tmp` isn't proved to be in live memory
}

bad_same_arena :: proc(names: []string, a: Allocator) {
	_ = process(names, a, a) // ERROR: `process(names, a, a)` uses `a`, but `arena(a)` isn't owned here
}

// The first `free_all` frees `names` too.
bad_names_in_scratch :: proc(names: []string, out, scratch: Allocator) -> (last: string) {
	for name in names { // ERROR: elements of `names` aren't proved to be in live memory
		tmp := strings.concatenate({name, "\n"}, scratch)
		last = strings.clone(tmp, out)
		free_all(scratch)
	}
	return
}

bad_call_with_names_in_scratch :: proc(names: []string, out, scratch: Allocator) {
	_ = process(names, out, scratch) // ERROR: `process` needs live memory in `names`
}

bad_result_after_reset :: proc(names: []string, out, scratch: Allocator) {
	last := process(names, out, scratch)
	free_all(out)
	_ = strings.clone(last, scratch) // ERROR: but `last` isn't proved to be in live memory
}

bad_live_result :: proc(name: string, a: Allocator) -> string {
	return name // ERROR: `bad_live_result` ensures `return in a`, but `name in a` isn't proved
}

bad_empty :: proc(name: string, a: Allocator) -> string {
	if name != "" {
		return name // ERROR: `bad_empty` ensures `return == ""`
	}
	return name
}
