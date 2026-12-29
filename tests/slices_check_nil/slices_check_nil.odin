package slices_check_nil

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

// `nil` has no elements, so the index is checked instead.
unchecked :: proc(n: int, a: Allocator) {
	xs := make([]int, n, a)
	xs[0] = 1
	x := &xs[1]
	x^ = 2
	delete(xs, a)
}

pointers :: proc(nodes: []^Node, a: Allocator) {
	nodes[0].value = 1 // ERROR: `nodes[0].value` may access memory through `nil`
	if n := nodes[1]; n != nil {
		n.value = 1
	}
}
