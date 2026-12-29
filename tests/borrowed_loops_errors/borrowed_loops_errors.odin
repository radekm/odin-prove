package borrowed_loops_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	value: int,
}

look :: proc(n: ^Node) {
}

destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

bad_free :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
		n = next
	}
}

bad_free_source :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		free(first, a) // ERROR: `list(first, a)` is owned outside of the loop, but no invariant mentions it
	}
}

bad_store :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		n.value = 1
		n.next = nil // ERROR: `n.next` is in memory which is only borrowed
	}
}

bad_after_free :: proc(first: ^Node, a: Allocator) {
	found: ^Node
	for n := first; n != nil; n = n.next {
		found = n
	}
	destroy(first, a)
	look(found) // ERROR: `destroy` requires `list(first, a)`, it was borrowed from `list(first, a)`
}

bad_after_free_of_part :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil && n.value != 1 {
		n = n.next
	}
	if first == nil {
		return
	}
	next := first.next
	free(first, a)
	look(next)
	look(n) // ERROR: `free(first, a)`, it was borrowed from `owns first from a`
}

// The new node is reachable only through the changed pointer.
bad_after_change :: proc(first, other: ^Node, a: Allocator) {
	n := first
	for i := 0; i < 3 && n != nil; i += 1 {
		n = n.next
	}
	first.next = other
	if n != nil {
		look(n) // ERROR: `first.next` was changed, it was borrowed from
	}
}

bad_owned_too :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: needs live memory in `first`
	}
}

bad_dead_source :: proc(first: ^Node, a: Allocator) {
	n := first
	free(first, a)
	for n != nil { // ERROR: but `n` isn't proved to be in live memory
		n = n.next
	}
}

bad_list_in_invariant :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: invariants own memory reachable from `first`
	}
}

bad_list_in_later_invariant :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: invariants own memory reachable from `first`
	}
}

bad_part_in_invariant :: proc(first: ^Node, a: Allocator) {
	if first == nil {
		return
	}
	m := first.next
	for n := first; n != nil; n = n.next { // ERROR: invariants own memory reachable from `first`
		destroy(m, a)
		m = nil
	}
}

bad_reset :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: invariants own memory reachable from `first`
		free_all(a)
	}
}

// A reset arena can contain new memory, but the old one isn't there.
bad_reset_shared :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		free_all(a)
		look(first) // ERROR: isn't proved to be in live memory
	}
}

bad_reset_before_next :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: must hold after each iteration
		next := n.next
		free_all(a)
		n = next
	}
}

bad_reset_name :: proc(first: ^Node, scratch, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: invariants own memory reachable from `first`
		free_all(scratch)
	}
}

bad_other_list :: proc(first, other: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: `live n from first` must hold after each iteration, but `n` isn't proved
		n = other
	}
}

bad_other_list_before :: proc(first, other: ^Node, a: Allocator) {
	n := other
	for n != nil { // ERROR: `live n from first` must hold before the loop, but `live n from first` isn't proved
		n = n.next
	}
}

bad_other_source :: proc(first, other: ^Node, a: Allocator) {
	n, m := first, other
	for n != nil && m != nil { // ERROR: must hold after each iteration, but `live n from first` isn't proved
		n, m = m, n
	}
}

bad_new :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil { // ERROR: `live n from first` must hold after each iteration, but `live n from first` isn't proved
		n = new(Node, a)
		if n != nil {
			n.name = ""
		}
	}
}

bad_new_when_empty :: proc(a: Allocator) {
	first, n: ^Node
	for i := 0; i < 3; i += 1 { // ERROR: `live n from first` must hold after each iteration
		n = new(Node, a)
	}
}

// Numbers can be changed in any iteration.
bad_number :: proc(first: ^Node, a: Allocator) {
	first.value = 1
	for n := first; n != nil; n = n.next {
		n.value = 2
	}
	if first.value != 1 {
		free(first, a)
	}
	first.value = 1 // ERROR: `first.value` isn't proved to be in live memory
}

bad_number_after_break :: proc(first: ^Node, a: Allocator) {
	first.value = 1
	for n := first; n != nil; n = n.next {
		look(n)
		break
	}
	if first.value != 1 {
		free(first, a)
	}
	first.value = 1 // ERROR: `first.value` isn't proved to be in live memory
}

bad_incomplete_predicate :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: predicate `incomplete_list` doesn't say it about all pointers
	}
}

// The body of the outer loop can't use the list either.
bad_nested :: proc(first: ^Node, a: Allocator) {
	for i := 0; i < 3; i += 1 {
		for n := first; n != nil; n = n.next { // ERROR: `list(n, a)` is owned outside of the loop
		}
	}
}

bad_nested_free :: proc(first: ^Node, a: Allocator) {
	for i := 0; i < 3; i += 1 { // ERROR: invariants own memory reachable from `first`
		for n := first; n != nil; n = n.next {
		}
		destroy(first, a)
	}
}

bad_store_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		kept.next = n // ERROR: but `n in a` isn't proved
	}
}

bad_moved_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	first.next, first.name = nil, ""
	n := first
	for i := 0; i < 3 && n != nil; i += 1 {
		n = n.next
	}
	kept.next = first
	if n != nil {
		look(n) // ERROR: only `first in a` is left
	}
}

bad_result :: proc(first: ^Node, a: Allocator) -> ^Node {
	for n := first; n != nil; n = n.next {
		if n.value == 1 {
			return n // ERROR: `bad_result` ensures `return in a`
		}
	}
	return nil
}
