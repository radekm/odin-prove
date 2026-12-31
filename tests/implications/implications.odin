package implications

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

total :: proc(n: ^Node) -> int {
	return 0 if n == nil else n.value + total(n.next)
}

destroy :: proc(n: ^Node, a: Allocator) {
	if n != nil {
		destroy(n.next, a)
		free(n, a)
	}
}

use_list :: proc(first: ^Node, a: Allocator) -> int {
	res := total(first)
	destroy(first, a)
	return res
}

create :: proc(a: Allocator) -> (n: ^Node, ok: bool, err: runtime.Allocator_Error) {
	n, err = new(Node, a)
	if err == nil && n.value == 1 {
		free(n, a)
		return
	}
	return n, true, err
}

use_created :: proc(a: Allocator) {
	n, ok, err := create(a)
	if ok && err == nil {
		free(n, a)
	}
}

choose :: proc(n: ^Node, is_new: bool, a: Allocator) -> ^Node {
	return new(Node, a) if is_new else n
}

use_chosen :: proc(n: ^Node, a: Allocator) {
	m := choose(n, true, a)
	free(m, a)
	if k := choose(n, false, a); k != nil {
		k.value = 1
	}
}

free_once :: proc(n: ^Node, a: Allocator) {
	is_freed := false
	for i in 0 ..< 3 {
		if !is_freed && i == 1 {
			free(n, a)
			is_freed = true
		}
	}
	if !is_freed {
		free(n, a)
	}
}

// Conditions in a chain must all hold.
chain :: proc(n: ^Node, x, y: bool, a: Allocator) {
	if x && y {
		free(n, a)
	}
}
