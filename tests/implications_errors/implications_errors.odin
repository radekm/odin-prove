package implications_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

create :: proc(a: Allocator) -> (n: ^Node, ok: bool, err: runtime.Allocator_Error) {
	n = new(Node, a)
	return n, true, nil // ERROR: `create` ensures `ok and err == nil ==> owns n from a`, but `owns n from a` isn't proved
}

only_first :: proc(a: Allocator) {
	n, ok, err := create(a)
	if ok {
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	}
	_ = err
}

only_second :: proc(a: Allocator) {
	n, ok, err := create(a)
	if err == nil {
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	}
	_ = ok
}

opposite :: proc(a: Allocator) {
	n, ok, err := create(a)
	if !ok && err != nil {
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	}
}

grouped :: proc(n: ^Node, x: bool) {
}

call :: proc(n: ^Node, x: bool) {
	grouped(n, x) // ERROR: `grouped` requires `x and (!x ==> n == nil) and (!x ==> n != nil or x)`, but `x` isn't proved
}
