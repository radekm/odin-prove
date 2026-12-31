package old_values_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first, last: ^Node,
	is_shared:   bool,
}

bad_push :: proc(list: ^List, n: ^Node) {
	n.next = list.last
	list.first = n
} // ERROR: but `n.next == old(list.first)` isn't proved

// `old` is only the value, the memory can be dead.
take :: proc(list: ^List, a: Allocator) -> ^Node {
	res := list.first
	free(res, a)
	return res
}

bad_use_after_take :: proc(list: ^List, a: Allocator) {
	n := take(list, a)
	n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
}

pop :: proc(list: ^List) -> ^Node {
	n := list.first
	list.first = n.next
	return n
}

// The first node isn't the one from the beginning anymore.
bad_current :: proc(list: ^List, a: Allocator) {
	n := pop(list)
	free(n, a)
	list.first.value = 1 // ERROR: `list.first.value` isn't proved to be in live memory
}

bad_twice :: proc(list: ^List, a: Allocator) {
	first := list.first
	n := pop(list)
	free(n, a)
	free(first, a) // ERROR: `free(first, a)` needs `owns first from a`, which isn't proved
}

bad_lost :: proc(list: ^List, a: Allocator) {
	free(list.first, a)
	list.first = nil
} // ERROR: `bad_lost` ensures `owns old(list.first)`, but

// It's still the same node, so it would have two owners.
bad_two_owners :: proc(list: ^List) {
	list.is_shared = true
} // ERROR: `bad_two_owners` ensures `owns list and owns old(list.first) and owns list.first`, but

bad_unowned :: proc(list: ^List) -> ^Node {
	return nil
}

bad_in_predicate :: proc(list: ^List, a: Allocator) -> ^Node {
	return nil
}

bad_condition :: proc(list: ^List) -> ^Node {
	return list.first.next if list.first != nil else nil
}

// The invariant is about the beginning of the procedure, not of the loop.
bad_loop :: proc(list: ^List) {
	list.first = list.last
	list.last = nil
	for _ in 0 ..< 3 { // ERROR: invariant `list.first == old(list.first)` must hold before the loop, but
		list.is_shared = true
	}
}

bad_boolean :: proc(list: ^List, n: ^Node, a: Allocator) {
	list.is_shared = !list.is_shared
	if !list.is_shared {
		free(n, a)
	}
} // ERROR: `bad_boolean` ensures `old(list.is_shared) ==> owns n from a`, but `owns n from a` isn't proved

bad_contradiction :: proc(list: ^List) {
	list.first = nil
}

// Other fields are forgotten.
bad_forgotten :: proc(list: ^List, a: Allocator) {
	n := list.first
	next := n.next
	set_value(n)
	free(n.next, a) // ERROR: `free(n.next, a)` needs `owns n.next from a`, which isn't proved
	_ = next
}

set_value :: proc(n: ^Node) {
	n.value = 1
}
