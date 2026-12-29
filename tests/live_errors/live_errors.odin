package live_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	other: ^Node,
	name:  string,
	value: int,
}
Pair :: struct {
	first, second: ^Node,
}
Names :: struct {
	list: []string,
}

look :: proc(n: ^Node) {
}

look_at_names :: proc(names: []string) {
}

bad_free :: proc(n: ^Node, a: Allocator) {
	free(n, a) // ERROR: needs `owns n from a`, which isn't proved
}

bad_store :: proc(n, m: ^Node) {
	n.value = m.value
	n.next = nil // ERROR: `n.next` is in memory which the caller only keeps live
}

bad_store_string :: proc(n: ^Node) {
	n.name = "a" // ERROR: `n.name` is in memory which the caller only keeps live
}

bad_store_all :: proc(n, m: ^Node) {
	n^ = m^ // ERROR: `n^` is in memory which the caller only keeps live
}

bad_store_to_arena :: proc(n: ^Node, a: Allocator) {
	added := new(Node, a)
	insert(added, a)
	added.next = n // ERROR: but `n in a` isn't proved
}

insert :: proc(n: ^Node, a: Allocator) {
}

bad_after_free :: proc(n: ^Node, a: Allocator) {
	free(n, a)
	look(n) // ERROR: `look` needs live memory in `n` and everything reachable from it, but `n` isn't proved
}

bad_reachable :: proc(n: ^Node, a: Allocator) {
	look(n) // ERROR: but `n.next` isn't proved to be in live memory
}

bad_dangling_field :: proc(a: Allocator) {
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	n.next = m
	look(n)
	free(m, a)
	look(n) // ERROR: but `m` isn't proved to be in live memory
}

// The list says nothing about `other` and `name`.
bad_incomplete_predicate :: proc(first: ^Node, a: Allocator) {
	look(first) // ERROR: but predicate `incomplete_list` doesn't say it about all pointers in its memory
}

// Both arguments can't be freed and live at the same time.
bad_overlapping :: proc(n: ^Node, a: Allocator) {
	n.next, n.other, n.name = nil, nil, ""
	look(n)
	free_first(n, n, a) // ERROR: `free_first` needs live memory in `second`
}

free_first :: proc(first, second: ^Node, a: Allocator) {
	free(first, a)
	second.value = 1
}

bad_number_after_call :: proc(n: ^Node, a: Allocator) {
	n.next, n.other, n.name, n.value = nil, nil, "", 1
	look(n)
	if n.value != 1 {
		free(n, a)
	}
	n.value = 2 // ERROR: `n.value` isn't proved to be in live memory
}

bad_reset :: proc(n: ^Node, a: Allocator) {
	reset(n, a) // ERROR: `reset` needs live memory in `n`
}

reset :: proc(n: ^Node, a: Allocator) {
	free_all(a)
	n.value = 1
}

bad_pair :: proc(pair: Pair, a: Allocator) {
	pair.second.value = 1
	free(pair.first, a)
	pair.second.value = 1
	pair.first.value = 1 // ERROR: `pair.first.value` isn't proved to be in live memory
}

bad_pair_argument :: proc(first, second: ^Node, a: Allocator) {
	pair: Pair
	pair.first, pair.second = first, second
	free(second, a)
	bad_pair(pair, a) // ERROR: `bad_pair` needs live memory in `pair.second`
}

bad_structure_from_memory :: proc(a: Allocator) {
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	n.next = m
	free_original(n^, n, a)
	n.next = m // ERROR: `n.next` isn't proved to be in live memory
}

bad_field_after_free :: proc(a: Allocator) {
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	n.next = m
	free(m, a)
	free_original(n^, n, a) // ERROR: `free_original` needs live memory in `copy.next`
}

free_original :: proc(copy: Node, original: ^Node, a: Allocator) {
	free(original, a)
	if copy.next != nil {
		copy.next.value = 1
	}
}

bad_loop :: proc(n: ^Node, a: Allocator) {
	n.next, n.other, n.name = nil, nil, ""
	for i := 0; i < 3; i += 1 {
		look(n) // ERROR: is owned outside of the loop, but no invariant mentions it
	}
}

bad_changed_slice :: proc(names, others: []string) {
	names := names
	for name in names { // ERROR: `names` may be changed in the loop
		names = others
	}
}

bad_changed_unrolled :: proc(names, others: []string) {
	names := names
	#unroll(4) for name in names { // ERROR: `names` may be changed in the loop
		names = others
	}
}

bad_changed_field :: proc(names: ^Names, others: []string, a: Allocator) {
	for name in names.list { // ERROR: `names.list` may be changed in the loop
		names.list = others
	}
}

bad_changed_by_call :: proc(names: ^Names, others: []string) {
	for name in names.list { // ERROR: `names.list` may be changed in the loop
		look_at_names(others)
	}
}

bad_changed_structure :: proc(others: []string) {
	names: Names
	names.list = others
	for name in (names.list) { // ERROR: `(names.list)` may be changed in the loop
		names.list = nil
	}
}

bad_owned_slice :: proc(numbers: []int, a: Allocator) {
	for number in numbers { // ERROR: elements of `numbers` aren't proved to be in live memory
	}
}

bad_elements :: proc(nodes: []^Node, a: Allocator) {
	for node in nodes {
		node.value = 1 // ERROR: `node.value` isn't proved to be in live memory
	}
}

elements_not_supported_yet :: proc(nodes: []^Node, a: Allocator) {
	look_at_nodes(nodes) // UNPROVED: passing an owned slice with unknown elements of type `^Node`
}

look_at_nodes :: proc(nodes: []^Node) {
	for node in nodes {
		node.value = 1
	}
}

bad_literal_in_arena :: proc(a: Allocator) {
	keep_names({"a"}, a) // ERROR: isn't proved
}

keep_names :: proc(names: []string, a: Allocator) {
}

not_supported_yet :: proc(m: map[int]int) { // UNPROVED: parameter `m` with type `map[int]int`
}
