package old_values_returned

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	nodes: []^Node,
}

contracts :: proc(list: ^List, n: ^Node, a: Allocator) -> ^Node {
	return nil
}

local :: proc(list: ^List) {
	n := list.first
	for n != nil {
		n = nil
	}
}

source :: proc(list: ^List) -> ^Node {
	return nil
}
