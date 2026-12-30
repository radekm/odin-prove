// It must not name `runtime.Allocator`, because then it would be exported.
package allocator_name

Allocator :: struct {
	p: ^int,
}

other_type :: proc(a := context.allocator) { // UNPROVED: parameter `a` with type `Allocator` isn't supported yet
	n := new(int, a)
	free(n, a)
}

own_type :: proc(a: Allocator) -> int { // UNPROVED: parameter `a` with type `Allocator` isn't supported yet
	return 0
}
