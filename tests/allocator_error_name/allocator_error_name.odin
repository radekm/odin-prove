package allocator_error_name

import "base:runtime"

Allocator_Error :: struct {
	text: ^int,
}

own_type :: proc(a: runtime.Allocator) {
	n, err := new(int, a)
	if err != nil { // ERROR: operation on types `Allocator_Error` and `untyped nil` isn't supported yet
		return
	}
	free(n, a)
}
