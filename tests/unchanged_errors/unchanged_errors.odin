package unchanged_errors

import "base:runtime"

Allocator :: runtime.Allocator

Position :: struct {
	node: ^Node,
	line: int,
}

Node :: struct {
	next:     ^Node,
	name:     string,
	position: Position,
	value:    int,
}

bad_field :: proc(n: ^Node) {
	n.next = nil
} // ERROR: but `unchanged n.next` isn't proved

bad_structure :: proc(n: ^Node) {
	n.position.line += 1
} // ERROR: but `unchanged n^` isn't proved, `.position.line` could have changed

// A part of the string starts at the same address.
bad_length :: proc(n: ^Node) {
	if len(n.name) > 0 {
		n.name = n.name[:len(n.name) - 1]
	}
} // ERROR: but `unchanged n.name` isn't proved

bad_node :: proc(n: ^Node) {
	n.next = n.next.next
} // ERROR: but `unchanged n.next` isn't proved

bad_new :: proc(n: ^Node, a: Allocator) {
	free(n.next, a)
	n.next = new(Node, a)
}

bad_hidden :: proc(n: ^Node, a: Allocator) {
}

bad_loop :: proc(n: ^Node, count: int) {
	for _ in 0 ..< count { // ERROR: must hold after each iteration, but `unchanged n.next` isn't proved
		n.next = nil
	}
}

// The invariant is about the beginning of the procedure, not of the loop.
bad_before_loop :: proc(n: ^Node, count: int) {
	n.next = nil
	for _ in 0 ..< count { // ERROR: but `unchanged n.next` isn't proved
		n.value += 1
	}
}

keep_name :: proc(n: ^Node) {
	n.next = nil
}

// Nothing is said about the other fields.
bad_other :: proc(n: ^Node, a: Allocator) {
	next := n.next
	keep_name(n)
	free(n.next, a) // ERROR: `free(n.next, a)` needs `owns n.next from a`, but only `owns n` is proved
	_ = next
}

free_next :: proc(n: ^Node, a: Allocator) {
	free(n.next, a)
}

// The pointer is the same, but its memory isn't live anymore.
bad_dead :: proc(n: ^Node, a: Allocator) {
	free_next(n, a)
	n.next.value = 1 // ERROR: `n.next.value` isn't proved to be in live memory
}

bad_contradiction :: proc(n: ^Node) {
}
