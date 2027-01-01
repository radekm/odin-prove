package predicate_numbers_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	data:     ^int,
	is_freed: bool,
	next:     ^Node,
}

look :: proc(n: ^Node) -> int {
	return 0
}

mark :: proc(n: ^Node) {
	n.is_freed = true
}

find :: proc(n: ^Node, a, b: Allocator) -> ^Node {
	return n
}

// Nobody has proved that `data` is `nil` when `mark` sets the flag.
bad_call :: proc(n: ^Node, a, b: Allocator) {
	mark(n)
	if n.is_freed && n.data != nil {
		free(n.data, b) // ERROR: isn't proved
	}
}

bad_borrowed :: proc(n: ^Node, a, b: Allocator) {
	found := find(n, a, b)
	if found != nil {
		found.is_freed = true
	}
} // ERROR: numbers in its memory could have been changed through a borrowed pointer

bad_list :: proc(n: ^Node, a: Allocator) {
	look(n) // ERROR: predicate `nodes` depends on numbers or booleans in its memory
}
