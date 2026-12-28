package borrowed_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	other: ^Node,
	name:  string,
	value: int,
}

find :: proc(first: ^Node, name: string) -> ^Node {
	return first
}

pick :: proc(first, second: ^Node) -> ^Node {
	return second
}

name_of :: proc(n: ^Node) -> string {
	return n.name
}

names_of :: proc(names: []string) -> []string {
	return names
}

look :: proc(n: ^Node) {
}

look_at_name :: proc(name: string) {
}

keep :: proc(n: ^Node, a: Allocator) {
}

restore :: proc(n: ^Node, a: Allocator) {
}

take :: proc(n: ^Node, a: Allocator) {
	free(n, a)
}

bad_after_free :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	free(first, a)
	if found != nil {
		found.value = 1 // ERROR: `found.value` isn't proved to be in live memory
	}
}

// Any part of the list can be the one which was found.
bad_after_free_of_other :: proc(first: ^Node, a: Allocator) {
	if first == nil || first.next == nil {
		return
	}
	found := find(first, "")
	next := first.next
	first.next = nil
	free(next, a)
	look(found) // ERROR: `first.next` was changed, it was borrowed from `owns first from a`
}

bad_after_call :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	take(first, a)
	look(found) // ERROR: `take` requires `owns n from a`, it was borrowed from
}

bad_after_borrow :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	restore(first, a)
	look(found) // ERROR: isn't proved to be in live memory
}

bad_after_reset :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	free_all(a)
	look(found) // ERROR: isn't proved to be in live memory
}

bad_shared_after_reset :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	free_all(a)
	look(found) // ERROR: isn't proved to be in live memory
}

// The name isn't in the block, but in the arena.
bad_name_after_reset :: proc(n: ^Node, scratch, a: Allocator) {
	name := name_of(n)
	free_all(scratch)
	n.value = 1
	look_at_name(name) // ERROR: isn't proved to be in live memory
}

bad_name_in_list_after_reset :: proc(n: ^Node, scratch, a: Allocator) {
	name := name_of(n)
	n.value = 1
	free_all(scratch)
	n.value = 1
	look_at_name(name) // ERROR: isn't proved to be in live memory
}

// Without `from` the result can be from both parameters.
bad_other_source :: proc(first, second: ^Node, a: Allocator) {
	found := pick(first, second)
	free(first, a)
	look(found) // ERROR: isn't proved to be in live memory
}

bad_free :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	free(found, a) // ERROR: `free(found, a)` needs `owns found from a`, which isn't proved
}

bad_store :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	if found != nil {
		found.value = 1
		found.next = nil // ERROR: `found.next` is in memory which is only borrowed
	}
}

// The list would contain freed memory reachable through `found.next`.
bad_after_change :: proc(first, other: ^Node, a: Allocator) {
	found := find(first, "")
	first.next = other
	next := found.next // ERROR: `first.next` was changed
	free(other, a)
	look(next) // ERROR: but `next` isn't proved
}

bad_read_after_free :: proc(first: ^Node, a: Allocator) {
	next := find(first, "").next
	free(first, a)
	look(next) // ERROR: isn't proved to be in live memory
}

// Numbers could have been changed through `found`.
bad_number :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	first.value = 1
	found.value = 2
	if first.value != 1 {
		free(first, a)
	}
	first.value = 1 // ERROR: isn't proved to be in live memory
}

bad_number_in_call :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	first.value = 1
	look(found)
	if first.value != 1 {
		free(first, a)
	}
	first.value = 1 // ERROR: isn't proved to be in live memory
}

bad_number_in_loop :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	first.value = 1
	for i := 0; i < 3; i += 1 {
		if i == 2 {
			break
		}
		found.value = 2
	}
	if first.value != 1 {
		free(first, a)
	}
	first.value = 1 // ERROR: isn't proved to be in live memory
}

bad_store_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	kept.next = find(first, "") // ERROR: isn't proved
}

bad_moved_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	first.next, first.other, first.name = nil, nil, ""
	found := find(first, "")
	kept.next = first
	look(found) // ERROR: isn't proved to be in live memory
}

bad_return_owned :: proc(first: ^Node, a: Allocator) -> ^Node {
	return new(Node, a) // ERROR: `bad_return_owned` ensures `live return`, but
}

bad_return_shared :: proc(first, kept: ^Node, a: Allocator) -> ^Node {
	return kept // ERROR: `bad_return_shared` ensures `live return`, but `live kept` isn't proved
}

bad_return_borrowed :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	return find(n, "") // ERROR: `bad_return_borrowed` ensures `live return`, but
}

bad_return_from_other :: proc(first, second: ^Node) -> ^Node {
	return second // ERROR: but `live second from first` isn't proved
}

bad_return_from_any :: proc(first, second: ^Node) -> ^Node {
	return pick(first, second) // ERROR: ensures `live return from first`, but
}

bad_lost_source :: proc(first, second: ^Node) -> ^Node {
	n := first
	for i := 0; i < 3; i += 1 {
		n = n.next
	}
	return n // ERROR: ensures `live return from first`, but `live n from first` isn't proved
}

bad_source_in_loop :: proc(first, second: ^Node) {
	n := first
	for n != nil { // ERROR: invariant `live n from first` must hold after each iteration
		n = second
	}
}

bad_hidden_source :: proc(first, second: ^Node) -> ^Node {
	first := first
	for first != nil { // ERROR: `live first from first` must hold after each iteration, but `live first from first` isn't
		first = second
	}
	return first
}

// Only the parameter is used after `from`, not the variable which hides it.
bad_hidden_before_loop :: proc(first, second: ^Node) {
	first := second
	for first != nil { // ERROR: `live first from first` must hold before the loop, but `live first from first` isn't
		first = first.next
	}
}

bad_after_loop :: proc(first: ^Node, a: Allocator) {
	found: ^Node
	for i := 0; i < 3; i += 1 {
		found = find(first, "")
		look(found)
	}
	look(found) // ERROR: isn't proved to be in live memory
}

bad_before_loop :: proc(first: ^Node, a: Allocator) {
	found := find(first, "")
	for i := 0; i < 3; i += 1 {
		look(found) // ERROR: invariant `list(first, a)` must hold before the loop
	}
}

bad_reset_in_loop :: proc(first: ^Node, scratch, a: Allocator) {
	name := name_of(first)
	for i := 0; i < 3; i += 1 {
		look_at_name(name) // ERROR: isn't proved to be in live memory
		free_all(scratch)
	}
}

literal_not_supported_yet :: proc() {
	names := names_of({"a"}) // UNPROVED: borrowing from slice literal
	for name in names {
		look_at_name(name)
	}
}
