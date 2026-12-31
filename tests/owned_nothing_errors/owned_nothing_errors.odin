package owned_nothing_errors

import "base:runtime"

Allocator :: runtime.Allocator

destroy :: proc(xs: []int, a: Allocator) {
	delete(xs, a)
}

destroy_both :: proc(xs, ys: []int, a: Allocator) {
	delete(xs, a)
	delete(ys, a)
}

// It isn't `nil` and `delete` would free the whole block.
bad_empty_part :: proc(xs: []int, a: Allocator) {
	destroy(xs[:0], a) // ERROR: `destroy` requires `owns xs from a`, but
}

bad_empty_result :: proc(a: Allocator) -> []int {
	xs := make([]int, 3, a)
	return xs[:0] // ERROR: `bad_empty_result` ensures `owns return from a`, but
}

bad_part :: proc(a: Allocator) -> []int {
	xs := make([]int, 3, a)
	return xs[1:] // ERROR: `bad_part` ensures `owns return from a`, but
}

bad_twice :: proc(a: Allocator) {
	xs := make([]int, 3, a)
	destroy_both(xs, xs, a) // ERROR: `destroy_both` requires `owns xs from a and owns ys from a`, but
}

bad_after :: proc(xs: []int, a: Allocator) {
	destroy(xs, a)
	xs[0] = 1 // ERROR: `xs[0]` isn't proved to be in live memory
}

not_nil :: proc(xs: []int, a: Allocator) {
}

bad_nil :: proc(a: Allocator) {
	xs := make([]int, 3, a)
	not_nil(xs, a) // ERROR: but `xs != nil` isn't proved
}

// The path with `nil` must be verified too.
bad_nil_path :: proc(xs: []int, p: ^int, a: Allocator) {
	if xs == nil {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	delete(xs, a)
}

make_slice :: proc(count: int, a: Allocator) -> []int {
	return make([]int, count, a)
}

bad_nil_result :: proc(p: ^int, a: Allocator) {
	xs := make_slice(3, a)
	if xs == nil {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

// Pointers can't be `nil`.
destroy_pointer :: proc(p: ^int, a: Allocator) {
	free(p, a)
}

bad_pointer :: proc(a: Allocator) {
	destroy_pointer(nil, a) // ERROR: `destroy_pointer` requires `owns p from a`, but
}
