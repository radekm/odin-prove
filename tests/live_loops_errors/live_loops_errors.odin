package live_loops_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	value: int,
}

look :: proc(n: ^Node) {
}

create :: proc(a: Allocator) -> ^Node {
	return new(Node, a)
}

bad_missing_invariant :: proc(first: ^Node) {
	n := first
	for n != nil {
		n = n.next // ERROR: `n.next` isn't proved to be in live memory
	}
}

// Otherwise `n` could be read after it's freed.
bad_owned :: proc(n: ^Node, a: Allocator) {
	n := n
	for i := 0; i < 3; i += 1 { // ERROR: but `live n` isn't proved, only `owns n from a` is
		n.value += 1
	}
	free(n, a)
	n.value = 1
}

bad_owned_list :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: but `live n` isn't proved
		n = n.next
	}
}

// Otherwise `n` could be read after the arena is reset.
bad_in_arena :: proc(first: ^Node, a: Allocator) {
	n := first
	for i := 0; i < 3; i += 1 { // ERROR: invariant `live n` must hold before the loop, but `live n` isn't proved
		n.value += 1
	}
	free_all(a)
	n.value = 1
}

bad_in_parameter :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: but `live n` isn't proved
		n = n.next
	}
}

bad_owned_in_iteration :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: invariant `live n` must hold after each iteration
		n = new(Node, a)
	}
}

bad_shared_in_iteration :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: invariant `live n` must hold after each iteration
		n = create(a)
	}
}

bad_in_some_iteration :: proc(first, other: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: invariant `live n` must hold after each iteration
		if n.value == 1 {
			n = other
		} else {
			n = n.next
		}
	}
}

bad_inner_loop :: proc(first: ^Node) {
	n := first
	for n != nil { // ERROR: invariant `live n` must hold after each iteration
		for i := 0; i < 3; i += 1 {
			n = n.next // ERROR: `n.next` isn't proved to be in live memory
		}
	}
}

bad_after_free :: proc(first: ^Node, a: Allocator) {
	n := first
	free(n, a)
	for n != nil { // ERROR: but `live n` isn't proved
		n = n.next
	}
}

bad_store :: proc(first: ^Node) {
	n := first
	for n != nil {
		n.value = 1
		next := n.next
		n.next = nil // ERROR: `n.next` is in memory which the caller only keeps live
		n = next
	}
}

bad_store_string :: proc(first: ^Node) {
	n := first
	for n != nil {
		n.name = "a" // ERROR: `n.name` is in memory which the caller only keeps live
		n = n.next
	}
}

bad_free :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a) // ERROR: needs `owns n from a`, which isn't proved
		n = next
	}
}

bad_result :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := first
	for n != nil {
		if n.value == 1 {
			return n // ERROR: `bad_result` ensures `return in a`, but `n in a` isn't proved
		}
		n = n.next
	}
	return nil
}

bad_store_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		kept.next = n // ERROR: but `n in a` isn't proved
	}
}

bad_takes_over :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		take(n, a) // ERROR: `take` requires `owns n from a`, but `owns n from a` isn't proved
	}
}

take :: proc(n: ^Node, a: Allocator) {
	free(n, a)
}

bad_source_with_arena :: proc(a: Allocator) {
	names := [2]string{string(make([]u8, 3, a)), ""}
	for _ in 0 ..< 3 { // ERROR: invariants own memory reachable from `names`, so nothing can be `live` from there
		free_all(a)
	}
}
