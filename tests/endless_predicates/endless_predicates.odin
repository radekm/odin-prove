package endless_predicates

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	other: ^Node,
	nodes: []^Node,
}

look :: proc(n: ^Node, a: Allocator) {
	free(n, a) // it isn't verified, because the contract makes no sense
}
