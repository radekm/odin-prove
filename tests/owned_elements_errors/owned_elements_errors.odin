package owned_elements_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Link :: struct {
	next: ^Link,
}

Entry :: struct {
	node:    ^Node,
	is_used: bool,
}

look :: proc(n: ^Node) -> int {
	return n.value
}

look_at_all :: proc(nodes: []^Node) {
}

look_at_links :: proc(links: []^Link) {
}

mark :: proc(entries: []Entry) {
	if len(entries) > 0 {
		entries[0].is_used = true
	}
}

find :: proc(nodes: []^Node) -> ^Node {
	return nodes[0]
}

destroy :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
	delete(nodes, a)
}

shuffle :: proc(nodes: []^Node) {
}

bad_twice :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
	free(nodes[0], a) // ERROR: isn't proved
}

bad_same_element :: proc(nodes: []^Node, i, j: int, a: Allocator) {
	free(nodes[i], a)
	free(nodes[j], a) // ERROR: isn't proved
}

bad_neighbor :: proc(nodes: []^Node, a: Allocator) {
	for n, i in nodes {
		free(nodes[0], a) // ERROR: isn't proved
	}
}

// The loop frees every element, so the invariant can't say that all of them are still owned.
bad_invariant :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes { // ERROR: for element `nodes[
		free(n, a)
	}
}

bad_missing_index :: proc(nodes: []^Node, a: Allocator) {
	i := 0
	for i < len(nodes) { // ERROR: must hold after each iteration
		free(nodes[i], a)
	}
}

bad_return :: proc(nodes: []^Node, i: int, a: Allocator) {
	free(nodes[i], a)
} // ERROR: for element `nodes[i]`

// Both elements would be the same node.
bad_duplicate :: proc(nodes: []^Node, a: Allocator) {
	if len(nodes) > 1 {
		free(nodes[1], a)
		nodes[1] = nodes[0]
	}
} // ERROR: for element `nodes[

bad_copy :: proc(nodes: []^Node, a: Allocator) -> int {
	n := nodes[0]
	destroy(nodes, a)
	return n.value // ERROR: `n.value` isn't proved to be in live memory
}

bad_found :: proc(nodes: []^Node, a: Allocator) -> int {
	n := find(nodes)
	free(nodes[1], a)
	return n.value // ERROR: isn't proved to be in live memory
}

bad_shuffled :: proc(nodes: []^Node, a: Allocator) -> int {
	n := nodes[0]
	shuffle(nodes)
	n.value = 1
	return nodes[0].value // ERROR: isn't proved to be in live memory
}

bad_look :: proc(nodes: []^Node, i: int, a: Allocator) {
	free(nodes[i], a)
	look_at_all(nodes) // ERROR: isn't proved to be in live memory
}

bad_reset :: proc(nodes: []^Node, a, b: Allocator) {
	free_all(a)
	if len(nodes) > 0 {
		look(nodes[0]) // ERROR: isn't proved to be in live memory
	}
}

bad_reset_returned :: proc(nodes: []^Node, a, b: Allocator) {
	free_all(a)
} // ERROR: ownership of elements was lost: `free_all(a)`

bad_allocator :: proc(nodes: []^Node, a, b: Allocator) {
	free(nodes[0], b) // ERROR: but only `owns nodes[0] from a` is proved
}

bad_bounds :: proc(nodes: []^Node, count: int, a: Allocator) {
	first_ones(nodes, count, a) // ERROR: it isn't proved that `nodes[:count]` is in bounds
}

first_ones :: proc(nodes: []^Node, count: int, a: Allocator) {
}

bad_rest :: proc(nodes: []^Node, count: int, a: Allocator) {
	if count < len(nodes) {
		free(nodes[count], a) // ERROR: isn't proved
	}
}

// The array could have become shorter.
bad_ordered :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	for i := 0; i < len(nodes); i += 1 {
		free(nodes[i], a)
		ordered_remove(nodes, i)
		if i < len(nodes) {
			look(nodes[i])
			free(nodes[i], a)
			look(nodes[i]) // ERROR: isn't proved to be in live memory
		}
	}
}

bad_removed :: proc(nodes: ^[dynamic]^Node, i: int, a: Allocator) {
	free(nodes[i], a)
	n := nodes[0]
	if i != 0 {
		ordered_remove(nodes, 0)
		free(n, a)
	}
} // ERROR: isn't proved

bad_popped :: proc(nodes: ^[dynamic]^Node, a: Allocator) -> int {
	n := pop(nodes)
	free(n, a)
	return look(n) // ERROR: isn't proved to be in live memory
}

bad_unordered :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	last := nodes[len(nodes) - 1]
	free(nodes[0], a)
	unordered_remove(nodes, 0)
	if len(nodes) > 0 {
		free(last, a)
		look(nodes[0]) // ERROR: isn't proved to be in live memory
	}
}

bad_injected :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	first := nodes[0]
	if ok, _ := inject_at(nodes, 0, n); ok {
		free(nodes[1], a)
		look(first) // ERROR: isn't proved to be in live memory
	}
}

bad_appended :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	append(nodes, n, n)
} // ERROR: isn't proved

// The node is owned twice when `append` succeeds.
bad_kept :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	append(nodes, n)
} // ERROR: isn't proved

bad_shrunk :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	resize(nodes, 1)
	resize(nodes, 2)
} // ERROR: isn't proved

bad_part :: proc(nodes: []^Node, a: Allocator) {
	part := nodes[1:]
	free(part[0], a)
	look(nodes[1]) // ERROR: isn't proved to be in live memory
}

bad_address :: proc(nodes: []^Node, other: ^Node, a: Allocator) {
	p := &nodes[1]
	n := p^
	p^ = nil
	free(n, a)
	if nodes[1] != nil {
		look(other) // it can't happen
	}
	p^ = other
} // ERROR: isn't proved

bad_memory_of_elements :: proc(links: []^Link, a: Allocator) {
	look_at_links(links) // ERROR: doesn't say it about all pointers in the elements `x`
}

// Nobody has proved that `node` is owned when `mark` sets the flag.
bad_flag :: proc(entries: []Entry, a: Allocator) {
	mark(entries) // ERROR: depends on numbers or booleans in the elements
}

bad_changed_flag :: proc(entries: []Entry, a: Allocator) {
	entries[0].is_used = true
} // ERROR: for element `entries[0]`

bad_unknown :: proc(nodes, others: []^Node, a: Allocator) {
	copy(nodes, others)
} // ERROR: ownership of elements was lost: elements of `nodes` are changed at an unknown index

bad_arena :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	return nodes // UNPROVED: moving an array whose elements are owned by `each`
}

bad_loop :: proc(nodes: []^Node, a: Allocator) -> int {
	total := 0
	for n in nodes {
		total += look(n) // ERROR: isn't proved to be in live memory
	}
	return total
}

bad_overflow :: proc(nodes: []^Node, a: Allocator) {
	i := u8(0)
	for int(i) < len(nodes) { // ERROR: must hold after each iteration
		free(nodes[i], a)
		i += 1
	}
}

bad_string :: proc(names: []string, a: Allocator) {
	name := names[0][1:]
	delete(names[0], a)
	names[0] = ""
	if name == "x" { // ERROR: isn't proved to be in live memory
		return
	}
}

rest :: proc(nodes: []^Node, start: int, a: Allocator) {
}

// `nodes[j]` can be the freed element.
bad_overlap :: proc(nodes: []^Node, i, j: int, a: Allocator) {
	free(nodes[i], a)
	if i <= j && j <= len(nodes) {
		rest(nodes, j, a) // ERROR: for element `nodes[
	}
}

bad_start :: proc(nodes: []^Node, count: int, a: Allocator) {
	if count > len(nodes) {
		rest(nodes, count, a) // ERROR: it isn't proved that `nodes[start:]` is in bounds
	}
}

bad_other_allocator :: proc(nodes: []^Node, a, b: Allocator) {
	destroy(nodes, b) // ERROR: isn't proved
}

needs_twice :: proc(nodes: []^Node, a: Allocator) {
}

bad_needed_twice :: proc(nodes: []^Node, a: Allocator) {
	needs_twice(nodes, a) // ERROR: nothing is known about `nodes[
}

needs_common :: proc(nodes: []^Node, p: ^Node, a, b: Allocator) {
}

// Every element would own the same `p`.
bad_common :: proc(nodes: []^Node, p: ^Node, a, b: Allocator) {
	needs_common(nodes, p, a, b) // ERROR: isn't proved
}

// The rest is checked by freeing a node twice, which would be accepted if the elements before were described wrongly.
bad_after_shortening :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	if len(nodes) < 5 {
		return
	}
	resize(nodes, 2)
	append_nothing(nodes)
	if len(nodes) > 2 {
		last := nodes[2]
		_ = last
		free(n, a)
		free(n, a) // ERROR: isn't proved
	}
}

bad_after_clear :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	if len(nodes) > 0 {
		clear(nodes)
		resize(nodes, 1)
		if len(nodes) > 0 {
			first := nodes[0]
			_ = first
			free(n, a)
			free(n, a) // ERROR: isn't proved
		}
	}
}

bad_after_resize :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	if len(nodes) > 0 {
		resize(nodes, len(nodes) + 1)
		first := nodes[0]
		_ = first
		free(n, a)
		free(n, a) // ERROR: isn't proved
	}
}

bad_unnamed_reset :: proc(nodes: []^Node, a, b: Allocator) {
	free_all(a)
	if len(nodes) > 0 {
		look(nodes[0]) // ERROR: isn't proved to be in live memory
	}
}

first_entry :: proc(entries: []Entry, a: Allocator) -> ^Entry {
	return &entries[0]
}

bad_returned_flag :: proc(entries: []Entry, a: Allocator) {
	first_entry(entries, a).is_used = true
} // ERROR: numbers in the elements could have been changed through a borrowed pointer

bad_unknown_elements :: proc(nodes: []^Node, a: Allocator) {
	shuffle(nodes)
	look_at_all(nodes) // ERROR: isn't proved to be in live memory
}

bad_returned_without_elements :: proc(nodes: []^Node, a, b: Allocator) -> []^Node {
	return nodes // ERROR: `nodes[_]` isn't proved to be in live memory
}

bad_returned_other_part :: proc(nodes: []^Node, count: int, a, b: Allocator) -> []^Node {
	return nodes[count:] // ERROR: isn't proved to be in live memory
}

same_nodes :: proc(nodes: []^Node, a, b: Allocator) -> []^Node {
	return nodes
}

bad_returned_reset :: proc(nodes: []^Node, a, b: Allocator) {
	same := same_nodes(nodes, a, b)
	free_all(a)
	if len(same) > 0 {
		look(same[0]) // ERROR: isn't proved to be in live memory
	}
}

look_at_many :: proc(n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16: ^Node) {
}

bad_after_many :: proc(nodes: []^Node, n: ^Node, a: Allocator) {
	if len(nodes) < 17 {
		return
	}
	look_at_many(nodes[0], nodes[1], nodes[2], nodes[3], nodes[4], nodes[5], nodes[6], nodes[7], nodes[8], nodes[9], nodes[10], nodes[11], nodes[12], nodes[13], nodes[14], nodes[15], nodes[16])
	free(n, a)
	free(n, a) // ERROR: isn't proved
}
