package booleans

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value:    int,
	next:     ^Node,
	is_owned: bool,
}

short_name :: proc(path: string, new := false, a := context.allocator) -> string {
	res := path[1:] if len(path) > 1 else path
	return strings.clone(res, a) if new else res // UNPROVED: the contract of `strings.clone` is trusted
}

use_name :: proc(path: string, a: Allocator) -> bool {
	part := short_name(path)
	clone := short_name(path, true, a)
	defer delete(clone, a)
	return part == clone
}

pass_on :: proc(path: string, new: bool, a: Allocator) -> bool {
	name := short_name(path, new, a)
	defer if new {
		delete(name, a)
	}
	return name == "x"
}

find :: proc(first: ^Node, value: int) -> (n: ^Node, ok: bool) {
	if first != nil && first.value == value {
		return first, true
	}
	return nil, false
}

create :: proc(a: Allocator) -> (n: ^Node, ok: bool) {
	n = new(Node, a)
	return n, n != nil
}

use_created :: proc(a: Allocator) {
	if n, ok := create(a); ok {
		n.value = 1
		free(n, a)
	}
}

free_once :: proc(n: ^Node, a: Allocator) {
	is_freed := false
	for i in 0 ..< 3 {
		if !is_freed && i == n.value {
			free(n, a)
			is_freed = true
		}
		if is_freed {
			break
		}
	}
	if !is_freed {
		free(n, a)
	}
}

destroy :: proc(n: ^Node, a: Allocator) {
	if n.is_owned {
		free(n.next, a)
	}
	free(n, a)
}

make_owner :: proc(next: ^Node, is_owned: bool, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n^ = {next = next, is_owned = is_owned}
	destroy(n, a)
}

never :: proc(is_first: bool, n: ^Node, a: Allocator) {
	if !is_first {
		free(n, a)
		free(n, a)
	}
}
