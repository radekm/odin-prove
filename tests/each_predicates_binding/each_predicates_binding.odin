package each_predicates_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	nodes: []^Node,
	pair:  [2]^Node,
}

f :: proc(rows: [][]^Node, a: Allocator) {
}
