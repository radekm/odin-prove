package each_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	name:      string,
	next:      ^Node,
	allocator: Allocator,
	names:     []string,
	value:     int,
}

f :: proc(xs: []string, nodes: []Node, pointers: []^Node, rows: [][]string, array: [2]string, s: string, x: ^Node, a: Allocator) {
}
