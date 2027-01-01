package moved_elements_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value:   int,
	is_used: bool,
	name:    string,
	next:    ^Node,
}

look :: proc(n: ^Node) {
}

bad_other_allocator :: proc(nodes: []^Node, a, b: Allocator) -> []^Node {
	return nodes // ERROR: `owns x from b` doesn't say that all pointers in the elements `x` are from `a`
}

bad_unmentioned :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	return nodes // ERROR: `owns x from a` doesn't say that all pointers in the elements `x` are from `a`
}

bad_part :: proc(nodes: []^Node, count: int, a: Allocator) -> []^Node {
	return nodes // ERROR: `nodes[_] in a` isn't proved
}

bad_unnamed :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	return nodes // ERROR: doesn't say that all pointers in the elements `x` are from `a`
}

bad_list :: proc(first: ^Node, a, b: Allocator) -> ^Node {
	return first // ERROR: isn't proved
}

bad_mixed :: proc(nodes: []^Node, a, b: Allocator) -> []^Node {
	return nodes // ERROR: doesn't say that all pointers in the elements `x` are from `a`
}

bad_switched :: proc(nodes: []^Node, a, b: Allocator) -> []^Node {
	return nodes // ERROR: doesn't say that all pointers in the elements `x` are from `a`
}

bad_maybe :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	return nodes // ERROR: doesn't say that all pointers in the elements `x` are from `a`
}

bad_freed :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	if len(nodes) > 0 {
		free(nodes[0], a)
	}
	return nodes // ERROR: isn't proved
}

// The elements can't be freed anymore.
bad_free_after :: proc(nodes: []^Node, place: ^[]^Node, a: Allocator) {
	if len(nodes) > 0 {
		n := nodes[0]
		place^ = nodes
		n.value = 1
		free(n, a) // ERROR: isn't proved
	}
}

bad_free_first :: proc(first: ^Node, place: ^^Node, a: Allocator) {
	place^ = first
	if first != nil {
		free(first, a) // ERROR: isn't proved
	}
}

bad_reset :: proc(nodes: []^Node, place: ^[]^Node, a: Allocator) {
	place^ = nodes
	free_all(a)
	if len(nodes) > 0 {
		look(nodes[0]) // ERROR: isn't proved to be in live memory
	}
}

// `longer` still contains the last element.
bad_longer :: proc(nodes: [dynamic]^Node, place: ^[dynamic]^Node, a: Allocator) {
	nodes := nodes
	longer := nodes
	if len(nodes) > 1 {
		free(pop(&nodes), a)
		place^ = nodes // ERROR: isn't proved
		look(longer[len(longer) - 1])
	}
}

bad_longer_after_loop :: proc(nodes: [dynamic]^Node, place: ^[dynamic]^Node, a: Allocator) {
	nodes := nodes
	longer := nodes
	if len(nodes) > 1 {
		free(pop(&nodes), a)
		for _ in 0 ..< 2 {
		}
		place^ = nodes // ERROR: isn't proved
		look(longer[len(longer) - 1])
	}
}

// Ownership of the arena isn't lost.
keep_arena :: proc(n: ^Node, place: ^^Node, a: Allocator) {
	place^ = n
	free_all(a)
}

// Neither is the other node.
keep_second :: proc(first, second: ^Node, place: ^^Node, a: Allocator) {
	place^ = first
	free(second, a)
}

bad_cleared :: proc(nodes: [dynamic]^Node, count: int, place: ^[dynamic]^Node, a: Allocator) {
	nodes := nodes
	longer := nodes
	clear(&nodes)
	place^ = nodes // ERROR: isn't proved
	if len(longer) > 0 {
		look(longer[len(longer) - 1])
	}
}
