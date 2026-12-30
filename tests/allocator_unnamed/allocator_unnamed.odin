// It must not name the type of allocators, because then it would be exported.
package allocator_unnamed

import "core:strings"

Node :: struct {
	next: ^Node,
}

copy_name :: proc(name: string, a := context.allocator) -> string {
	return strings.clone(name, a) // UNPROVED: the contract of `strings.clone` is trusted
}

use_copy :: proc(a := context.allocator) {
	name := copy_name("x", a)
	delete(name, a)
}

delete_twice :: proc(a := context.allocator) {
	name := copy_name("x", a)
	delete(name, a)
	delete(name, a) // ERROR: `delete(name, a)`
}

destroy :: proc(first: ^Node, a := context.allocator) {
	if first != nil {
		destroy(first.next, a)
		free(first, a)
	}
}

reset :: proc(a := context.allocator) {
	n := new(Node, a)
	free_all(a)
	n.next = nil // ERROR: `n.next`
}
