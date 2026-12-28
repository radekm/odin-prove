package linked_list_check_nil

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	dead: bool,
}

push :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	if n == nil {
		return first
	}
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

not_nil :: proc(n: ^Node, a: Allocator) {
	if n.dead {
		n.next = nil
	}
}

bad_push :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	n.next = first // ERROR: `n.next` may access memory through `nil`
	return n
}

bad_second :: proc(first: ^Node, a: Allocator) -> bool {
	if first == nil {
		return false
	}
	return first.next.dead // ERROR: `first.next.dead` may access memory through `nil`
}

bad_after_loop :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		n = n.next
	}
	n.dead = true // ERROR: `n.dead` may access memory through `nil`
}
