package linked_list_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	dead: bool,
}

list_destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

bad_read_after_free :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		free(n, a)
		n = n.next // ERROR: `n.next` isn't proved to be in live memory
	}
}

bad_write_after_free :: proc(first: ^Node, a: Allocator) {
	if first != nil {
		free(first, a)
		first.dead = true // ERROR: `first.dead` isn't proved to be in live memory
	}
}

bad_free_twice :: proc(first: ^Node, a: Allocator) {
	alias := first
	free(first, a)
	free(alias, a) // ERROR: `free(alias, a)` needs `owns alias from a`, which isn't proved
}

bad_destroy_twice :: proc(first: ^Node, a: Allocator) {
	list_destroy(first, a)
	list_destroy(first, a) // ERROR: `list_destroy` requires `list(first, a)`, but `owns first from a` isn't proved
}

bad_allocator :: proc(first: ^Node, a, b: Allocator) {
	list_destroy(first, b) // ERROR: but `owns first from b` isn't proved, only `owns first from a` is
}

bad_free_allocator :: proc(first: ^Node, a, b: Allocator) {
	free(first, b) // ERROR: needs `owns first from b`, but only `owns first from a` is proved
}

bad_cycle :: proc(a: Allocator) -> ^Node {
	n := new(Node, a)
	n.next = n
	return n // ERROR: `bad_cycle` ensures `list(return, a)`, but `owns n from a` isn't proved
}

bad_push_freed :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	n.next = first
	free(first, a)
	return n // ERROR: `bad_push_freed` ensures `list(return, a)`, but `owns first from a` isn't proved
}

bad_not_advanced :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: invariant `list(n, a)` must hold after each iteration
		free(n, a)
	}
}

bad_missing_invariant :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next // ERROR: `n.next` isn't proved to be in live memory
		free(n, a)
		n = next
	}
}

bad_unmentioned :: proc(first, other: ^Node, a: Allocator) {
	for i := 0; i < 2; i += 1 {
		free(other, a) // ERROR: `list(other, a)` is owned outside of the loop
	}
}

bad_first_invariant :: proc(first: ^Node, a: Allocator) {
	n := first
	free(n, a)
	for n != nil { // ERROR: invariant `list(n, a)` must hold before the loop
		n = n.next
	}
}

bad_double_use :: proc(first: ^Node, a: Allocator) {
	destroy_two(first, first, a) // ERROR: `destroy_two` requires `list(second, a)`
}

destroy_two :: proc(first, second: ^Node, a: Allocator) {
	list_destroy(first, a)
	list_destroy(second, a)
}

bad_ending :: proc(first: ^Node, a: Allocator) {
	free(first, a)
} // ERROR: `bad_ending` ensures `list(first, a)`

bad_without_contract :: proc(a: Allocator) {
	n := new(Node, a)
	free(n, a)
	n.dead = true // ERROR: `n.dead` isn't proved to be in live memory
}
