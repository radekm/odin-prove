package predicate_numbers

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	data:     ^int,
	is_freed: bool,
	next:     ^Node,
}

look :: proc(n: ^Node) -> bool {
	return n.is_freed
}

mark :: proc(n: ^Node) {
	n.is_freed = true
}

// The predicate is unfolded for the call, so nothing is known about `is_freed` after it.
use :: proc(n: ^Node, a, b: Allocator) {
	if !look(n) && n.data != nil && !n.is_freed {
		free(n.data, a)
		n.data = nil
		mark(n)
	}
}

use_unchanged :: proc(n: ^Node, a: Allocator) -> bool {
	n.data = nil
	return look(n)
}

// The flag is a value of the parameter, so nothing can change it.
by_value :: proc(n: ^Node, has_data: bool, a: Allocator) {
	mark(n)
}
