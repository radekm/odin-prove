package live_values_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

Cursor :: struct {
	node: ^Node,
}

bad_not_borrowed :: proc(rest: ^string) -> string {
	return rest^
}

live_parameter :: proc(rest: string) {
}

plain :: proc(n: ^int) {
}

from_owned :: proc(rest: ^string) -> string {
	return ""
}

with_source :: proc(rest: ^string, s: string) {
}

loop_from_unknown :: proc(cursor: ^Cursor) {
	n: ^Node
	for n != nil {
	}
}
