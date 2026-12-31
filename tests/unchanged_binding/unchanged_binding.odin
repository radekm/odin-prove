package unchanged_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:   ^Node,
	values: [4]int,
	table:  map[int]int,
	value:  int,
}

List :: struct {
	nodes: []^Node,
}

contracts :: proc(n: ^Node, list: ^List, a: Allocator) -> ^Node {
	return nil
}

local :: proc(n: ^Node) {
	copy := n^
	for copy.value > 0 {
		copy.value -= 1
	}
}
