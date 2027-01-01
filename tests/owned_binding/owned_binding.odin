package owned_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	name:      string,
	allocator: Allocator,
	is_used:   bool,
}

f :: proc(nodes: []^Node, rows: [][]string, array: [2]^Node, count: int, big: i128, size: f32, s: string, p: ^Node, a: Allocator) {
}

next :: proc() -> (x: int, i: int, ok: bool) {
	return
}

loops :: proc(nodes: []^Node, a: Allocator) {
	for n, i in nodes {
	}
	for n in nodes {
	}
	for i in 0 ..< 3 {
	}
	for x, i in next() {
	}
	for x in f32(0) ..< 3 {
	}
}
