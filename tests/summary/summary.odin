package summary

import "base:runtime"

Allocator :: runtime.Allocator

never_called :: proc() {}

outer :: proc() {
	inner :: proc(p: ^int) {
		free(p, runtime.nil_allocator()) // ERROR: has no contract
	}
}

unsupported :: proc(m: map[int]int) {} // UNPROVED: parameter `m` with type `map[int]int`

wrong :: proc(p: ^int, a: Allocator) {
	free(p, a) // ERROR: isn't proved
}
