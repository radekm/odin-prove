package owned_fixed_arrays_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	key:  int,
	next: ^Node,
}

Table :: struct {
	count:   int,
	buckets: [8]^Node,
}

Entry :: struct {
	is_used: bool,
	node:    ^Node,
}

Entries :: struct {
	list: [4]Entry,
}

destroy :: proc(nodes: [4]^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
}

look :: proc(n: ^Node) {
}

look_at_table :: proc(t: ^Table) {
}

bad_twice :: proc(nodes: [4]^Node, a: Allocator) {
	destroy(nodes, a)
	destroy(nodes, a) // ERROR: nothing is known about `nodes[0]`
}

// Ownership belongs to the value, so copies share it.
bad_copy :: proc(nodes: [4]^Node, a: Allocator) {
	other := nodes
	free(other[1], a)
	destroy(nodes, a) // ERROR: for element `nodes[1]`
}

bad_struct_copy :: proc(t: ^Table, i, j: int, a: Allocator) {
	copy := t^
	free(copy.buckets[i], a)
	free(t.buckets[j], a) // ERROR: isn't proved
}

// The old value isn't tracked after the change, even though its first element is still live.
old_value :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	other := nodes
	nodes[1] = nil
	look(other[0]) // ERROR: isn't proved to be in live memory
}

bad_duplicate :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	nodes[0] = nodes[1]
	destroy(nodes, a) // ERROR: for element `nodes[1]`
}

bad_unknown_index :: proc(nodes: [4]^Node, i, j: int, a: Allocator) {
	free(nodes[i], a)
	free(nodes[j], a) // ERROR: isn't proved
}

bad_loop :: proc(nodes: [4]^Node, a: Allocator) {
	for _ in 0 ..< 2 {
		free(nodes[0], a) // ERROR: isn't proved
	}
}

// Another iteration has already read the same element.
bad_read_in_loop :: proc(nodes: [4]^Node, a: Allocator) {
	for i in 0 ..< 2 {
		n := nodes[0]
		free(nodes[i], a)
		look(n) // ERROR: isn't proved to be in live memory
	}
	destroy(nodes, a) // ERROR: nothing is known about `nodes[0]`
}

bad_range :: proc(nodes: [4]^Node, a: Allocator) {
	for i := 0; i < 4; i += 2 { // ERROR: it isn't proved that `nodes[i:]` is in bounds
		free(nodes[i], a)
	}
}

bad_bounds :: proc(nodes: [4]^Node, i: int, a: Allocator) {
	rest(nodes, i, a) // ERROR: it isn't proved that `nodes[i:]` is in bounds
}

rest :: proc(nodes: [4]^Node, i: int, a: Allocator) {
}

bad_after_call :: proc(t: ^Table, a: Allocator) {
	shuffle(t)
	look(t.buckets[0]) // ERROR: isn't proved to be in live memory
}

shuffle :: proc(t: ^Table) {
	t.buckets[0], t.buckets[1] = t.buckets[1], t.buckets[0]
}

first_entry :: proc(e: ^Entries, a: Allocator) -> ^Entry {
	return &e.list[0]
}

bad_changed_flag :: proc(e: ^Entries, a: Allocator) {
	entry := first_entry(e, a)
	entry.is_used = true
} // ERROR: `bad_changed_flag` ensures

bad_reset :: proc(nodes: [4]^Node, a: Allocator) {
	free_all(a)
	look(nodes[0]) // ERROR: isn't proved to be in live memory
}

bad_literal :: proc(n: ^Node, a: Allocator) {
	nodes := [4]^Node{n, nil, nil, n}
	destroy(nodes, a) // ERROR: for element `nodes[3]`
}

bad_missing_return :: proc(a: Allocator) -> [2]^Node {
	nodes: [2]^Node
	nodes[0] = new(Node, a)
	free(nodes[0], a)
	return nodes // ERROR: for element `return[0]`
}

unknown :: proc(t: ^Table) -> int {
	return t.count
}

bad_returned :: proc(t: ^Table, a: Allocator) -> ^Node {
	return t.buckets[0] // ERROR: isn't proved
}

same_node :: proc(nodes: [4]^Node, a: Allocator) -> ^Node {
	return nodes[2]
}

bad_borrowed :: proc(nodes: [4]^Node, i: int, a: Allocator) {
	n := same_node(nodes, a)
	free(nodes[i], a)
	look(n) // ERROR: isn't proved to be in live memory
}

bad_borrowed_from_consumed :: proc(nodes: [4]^Node, a: Allocator) {
	n := same_node(nodes, a)
	destroy(nodes, a)
	look(n) // ERROR: isn't proved to be in live memory
}

bad_arena :: proc(nodes: [4]^Node, place: ^Table, a: Allocator) {
	place.buckets[0] = nodes[0]
	destroy(nodes, a) // ERROR: for element `nodes[0]`
}

bad_arena_all :: proc(t: ^Table, place: ^^Table, a: Allocator) {
	n := t.buckets[0]
	place^ = t
	free(n, a) // ERROR: isn't proved
}

bad_arena_part :: proc(t: ^Table, place: ^^Table, a: Allocator) {
	place^ = t // ERROR: isn't proved
}

bad_slice :: proc(nodes: ^[4]^Node, i: int, a: Allocator) {
	part := nodes[1:]
	free(nodes[i], a)
	look(part[0]) // ERROR: isn't proved to be in live memory
}

bad_slice_changed :: proc(nodes: ^[4]^Node, a: Allocator) {
	part := nodes[1:]
	part[0] = nil
	free(nodes[2], a)
	part[1] = part[2]
} // ERROR: for element `nodes^[3]`

destroy_all :: proc(nodes: [4]^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
}

destroy_predicate :: proc(nodes: [4]^Node, a: Allocator) {
	destroy_all(nodes, a)
}

// `nil` isn't owned.
bad_changed_argument :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	nodes[0] = nil
	destroy_predicate(nodes, a) // ERROR: for element `nodes[0]`
}

bad_changed_in_loop :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	p := &nodes
	for _ in 0 ..< 2 {
		p[0] = nil
	}
	destroy_all(nodes, a) // ERROR: nothing is known about `nodes[0]`
}

bad_overwritten :: proc(nodes: ^[4]^Node, others: []^Node, a: Allocator) {
	copy(nodes[:], others)
	destroy(nodes^, a) // ERROR: elements of `nodes[:]` are changed at an unknown index
}

// The caller doesn't know that nodes from the end weren't freed.
bad_returned_rest :: proc(nodes: [4]^Node, a: Allocator) -> [4]^Node {
	return nodes // ERROR: `nodes[_]` isn't proved to be in live memory
}

Flagged :: struct {
	is_used: bool,
	next:    ^Node,
}

first_flagged :: proc(list: [4]^Flagged, a: Allocator) -> ^Flagged {
	return list[0]
}

bad_changed_flag_behind :: proc(list: [4]^Flagged, a: Allocator) {
	first := first_flagged(list, a)
	first.is_used = true
} // ERROR: `bad_changed_flag_behind` ensures

bad_moved :: proc(nodes: [4]^Node, place: ^[4]^Node, a: Allocator) {
	place^ = nodes
	destroy(nodes, a) // ERROR: nothing is known about `nodes[0]`
}

bad_zeros :: proc(nodes: ^[4]^Node, a: Allocator) {
	zeros := make([]^Node, 2, a)
	copy(nodes[:], zeros)
	delete(zeros, a)
	destroy_predicate(nodes^, a) // ERROR: elements of `nodes[:]` are changed at an unknown index
}
