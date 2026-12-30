package shapes

import "base:runtime"

Node :: struct {
	value: int,
	next:  ^Node,
}

Leaf :: struct {
	next: ^Leaf,
}

Tree :: struct {
	root: ^Leaf,
}

Point :: struct {
	x: int,
}

Named :: struct {
	point: ^Point,
	error: runtime.Allocator_Error,
}

first :: proc(node: ^Node = nil) -> ^Node {
	return node
}
