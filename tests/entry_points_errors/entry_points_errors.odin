package entry_points_errors

import "core:testing"

Node :: struct {
	next: ^Node,
}

main :: proc() {
	n := new(Node, context.temp_allocator)
	free_all(context.temp_allocator)
	if n != nil {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
}

@(test)
without_invariant :: proc(t: ^testing.T) {
	for _ in 0 ..< 3 {
		free_all(context.temp_allocator) // ERROR: is owned outside of the loop, but no invariant mentions it
	}
}

@(test)
other_arena :: proc(t: ^testing.T) {
	free_all(context.allocator) // ERROR: needs `arena(context.allocator)`, which isn't proved
}

call_main :: proc() {
	main() // ERROR: `main` requires `arena(context.temp_allocator)`, but `arena(context.temp_allocator)` isn't proved
}

after_main :: proc() {
	n := new(Node, context.temp_allocator)
	main()
	if n != nil {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
}

call_test :: proc(t: ^testing.T) {
	other_arena(t) // ERROR: `other_arena` has no contract
}
