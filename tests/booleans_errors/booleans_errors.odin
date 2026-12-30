package booleans_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

choose :: proc(n: ^Node, is_new: bool, a: Allocator) -> ^Node {
	return new(Node, a) if is_new else n
}

wrong_choice :: proc(n: ^Node, is_new: bool, a: Allocator) -> ^Node {
	return n if is_new else new(Node, a) // ERROR: `wrong_choice` ensures `is_new or live return from n`
}

free_chosen :: proc(n: ^Node, is_new: bool, a: Allocator) {
	m := choose(n, is_new, a)
	free(m, a) // ERROR: `free(m, a)` needs `owns m from a`
}

chosen_after_free :: proc(a: Allocator) {
	n := new(Node, a)
	m := choose(n, false, a)
	free(n, a)
	if m != nil {
		m.value = 1 // ERROR: `m.value` isn't proved to be in live memory
	}
}

not_checked :: proc(a: Allocator) {
	n, ok := create(a)
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	_ = ok
}

create :: proc(a: Allocator) -> (n: ^Node, ok: bool) {
	n = new(Node, a)
	return n, true // ERROR: `create` ensures `!ok or owns n from a`
}

take :: proc(n: ^Node, is_owned: bool, a: Allocator) {
	if is_owned {
		free(n, a)
	}
}

give :: proc(n: ^Node, a: Allocator) {
	take(n, true, a) // ERROR: `take` requires `!is_owned or owns n from a`
}

given :: proc(n: ^Node, x: bool, a: Allocator) {
	take(n, x, a)
	if x {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
	free(n, a)
}

free_in_loop :: proc(n: ^Node, a: Allocator) {
	is_freed := false
	for i in 0 ..< 3 { // ERROR: invariant `is_freed or owns n from a` must hold after each iteration
		if !is_freed {
			free(n, a)
			is_freed = i == 1
		}
	}
}

read_maybe_owned :: proc(n: ^Node, is_lost: bool, a: Allocator) {
	_ = choose(n, false, a) // ERROR: `choose` needs live memory in `n` and everything reachable from it
}

must_hold :: proc(x: bool) {
}

call :: proc(x: bool) {
	must_hold(!x) // ERROR: `must_hold` requires `x`, but `x` isn't proved
}

contradiction :: proc(x: bool) {
}
