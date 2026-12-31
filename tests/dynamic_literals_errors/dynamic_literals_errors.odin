#+feature dynamic-literals
package dynamic_literals_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Empty :: struct {}

wrong_allocator :: proc(a: Allocator) -> [dynamic]int {
	return {1} // ERROR: isn't proved that `return` uses allocator `a`
}

// Nothing is allocated for `{}`, so it has no allocator.
no_allocator :: proc(a: Allocator) -> (xs: [dynamic]int) {
	{
		context.allocator = a
		xs = {}
	}
	append(&xs, 1)
	return // ERROR: isn't proved that `xs` uses allocator `a`
}

after_delete :: proc() -> int {
	xs := [dynamic]int{1, 2}
	delete(xs)
	return xs[0] // ERROR: `xs[0]` isn't proved to be in live memory
}

freed_element :: proc(n: ^Node, a: Allocator) -> int {
	xs := [dynamic]^Node{nil, n}
	free(n, a)
	return xs[1].value // ERROR: `xs[1].value` isn't proved to be in live memory
}

reset :: proc(scratch: Allocator) -> int {
	free_all(scratch)
	return 1
}

// The memory is allocated before elements are evaluated.
reset_by_element :: proc(scratch: Allocator) {
	context.allocator = scratch
	xs := [dynamic]int{reset(scratch)} // ERROR: is lost before its elements are stored there
}

after_reset :: proc(scratch: Allocator) -> int {
	context.allocator = scratch
	xs := [dynamic]int{1}
	free_all(scratch)
	return xs[0] // ERROR: `xs[0]` isn't proved to be in live memory
}

give :: proc(scratch: Allocator) {
}

lost_arena :: proc(scratch: Allocator) {
	give(scratch)
	context.allocator = scratch
	xs := [dynamic]int{1} // ERROR: uses `context.allocator`, but `arena(scratch)` isn't owned here
}

// The allocation can fail.
failed :: proc(n: ^Node, a: Allocator) {
	xs := [dynamic]int{1}
	if len(xs) == 0 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

no_size :: proc() {
	xs := [dynamic]Empty{{}} // ERROR: elements with type `Empty` aren't supported yet
}

out_of_bounds :: proc() -> int {
	xs := [dynamic]int{1, 2}
	return xs[2] // ERROR: `xs[2]` is always out of bounds
}
