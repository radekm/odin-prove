package enumerations_errors

import "base:runtime"

Allocator :: runtime.Allocator

Status :: enum {
	Done,
	Failed,
}

Node :: struct {
	value: int,
}

create :: proc(a: Allocator) -> (n: ^Node, status: Status) {
	n = new(Node, a)
	return n, .Done if n != nil else .Failed
}

not_checked :: proc(a: Allocator) {
	n, status := create(a)
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	_ = status
}

checked_wrongly :: proc(a: Allocator) {
	n, status := create(a)
	if status == .Failed {
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
	}
}

wrong_status :: proc(a: Allocator) -> (n: ^Node, status: Status) {
	n = new(Node, a)
	return n, .Failed if n != nil else .Done // ERROR: `wrong_status` ensures `status != nil or owns n from a`
}

must_be_done :: proc(status: Status) {
}

call :: proc(status: Status) {
	must_be_done(.Done)
	must_be_done(status) // ERROR: `must_be_done` requires `status == nil`, but `status == nil` isn't proved
}

contradiction :: proc(status: Status) {
}
