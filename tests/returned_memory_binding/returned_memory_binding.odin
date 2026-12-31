package returned_memory_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

bad_binding :: proc(p, q: ^Node, a: Allocator) -> ^Node {
	return q
}

bad_live_pointer :: proc(rest: ^string) -> string {
	return rest^
}

bad_itself :: proc() -> ^Node {
	return nil
}

bad_cycle :: proc() -> (^Node, ^Node) {
	return nil, nil
}
