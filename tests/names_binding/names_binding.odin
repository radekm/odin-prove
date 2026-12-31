package names_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

contracts :: proc(n: ^Node, count: int, a: Allocator) -> (res: ^Node, ok: bool) {
	return
}

unnamed :: proc(n: ^Node) -> ^Node {
	for i in 0 ..< 3 {
	}
	return n
}

nothing :: proc() {
}

in_loop :: proc(p: ^^Node) {
	n := p^
	for i in 0 ..< 3 {
	}
}

current_value :: proc(p: ^^Node) -> ^Node {
	return p^
}
