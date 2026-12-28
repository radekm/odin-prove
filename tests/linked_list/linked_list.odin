package linked_list

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	dead: bool,
}

push :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	n.next = first
	return n
}

list_destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}
