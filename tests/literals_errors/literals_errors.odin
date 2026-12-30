package literals_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next, other: ^Node,
	value:       int,
}

Two :: struct {
	x, y: ^Node,
}

Box :: struct {
	two:   Two,
	nodes: [2]Node,
}

// The exported definition has only the number of fields.
Large :: struct {
	f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15: int,
	node:                                                                 ^Node,
	name:                                                                 string,
	sized:                                                                [size_of(u16)]^Node, // the verifier can't evaluate the length
}

wrong_field :: proc(first: ^Node, a: Allocator) -> ^Node {
	n := new(Node, a)
	if n == nil {
		return first
	}
	n^ = {other = first}
	return n // ERROR: `wrong_field` ensures `list(return, a)`
}

keeps_old_pointer :: proc(first, rest: ^Node, a: Allocator) {
	first^ = {next = rest}
	free(rest, a)
	first.next.value = 1 // ERROR: `first.next.value` isn't proved to be in live memory
}

lost_field :: proc(first: ^Node, a: Allocator) {
	rest := first.next
	first^ = {}
	free(first.next, a)
	if rest != nil {
		free(rest, a)
	}
	free(rest, a) // ERROR: `free(rest, a)` needs `owns rest from a`
}

freed_twice :: proc(x: ^Node, a: Allocator) {
	t := Two{x, x}
	free(t.x, a)
	free(t.y, a) // ERROR: `free(t.y, a)` needs `owns t.x from a`
}

wrong_order :: proc(x, y: ^Node, a: Allocator) {
	t := Two{y = x, x = y}
	free(t.x, a)
	x.value = 1
	y.value = 1 // ERROR: `y.value` isn't proved to be in live memory
}

positions :: proc(x, y: ^Node, a: Allocator) {
	t: Two = {x, y}
	free(t.y, a)
	t.x.value = 1
	y.value = 1 // ERROR: `y.value` isn't proved to be in live memory
}

swapped :: proc(x, y: ^Node, a: Allocator) {
	t := Two{x, y}
	t = {t.y, t.x}
	free(t.x, a)
	x.value = 1
	y.value = 1 // ERROR: `y.value` isn't proved to be in live memory
}

evaluation_order :: proc(p: ^Node, a: Allocator) -> Node {
	return {value = free_node(p, a), next = p.next} // ERROR: `p.next` isn't proved to be in live memory
}

free_node :: proc(p: ^Node, a: Allocator) -> int {
	free(p, a)
	return 1
}

freed_in_nested :: proc(x: ^Node, a: Allocator) {
	b := Box{two = {y = x}, nodes = {{}, {next = x}}}
	free(x, a)
	if b.nodes[0].next != nil {
		b.nodes[0].next.value = 1 // ERROR: isn't proved to be in live memory
	}
	b.two.y.value = 1 // ERROR: `b.two.y.value` isn't proved to be in live memory
}

freed_in_large :: proc(x: ^Node, a: Allocator) {
	l := Large{node = x}
	free(x, a)
	l.node.value = 1 // ERROR: `l.node.value` isn't proved to be in live memory
}

unknown_in_large :: proc() {
	l := Large{f0 = 1}
	if l.sized[0] != nil {
		l.sized[0].value = 1 // ERROR: `l.sized[0].value` isn't proved to be in live memory
	}
}

other_arena :: proc(n, m: ^Node, a, b: Allocator) {
	n^ = {next = m} // ERROR: `n^` is in memory from `a`, so it can contain only pointers `in a`
}

stored_to_live :: proc(n: ^Node) {
	n^ = {} // ERROR: `n^` is in memory which the caller only keeps live
}

look :: proc(b: Two) {
}

freed_argument :: proc(x: ^Node, a: Allocator) {
	free(x, a)
	look({y = x}) // ERROR: `look` needs live memory in `b.y` and everything reachable from it
}

local_address :: proc() -> Two {
	n: Node
	t: Two = {x = &n}
	return t // ERROR: `local_address` ensures `live return.x`
}

changed_in_loop :: proc() {
	t: Two
	for _ in 0 ..< 2 {
		n: Node
		t = {x = &n}
	}
	if t.x != nil {
		t.x.value = 1 // ERROR: `t.x.value` isn't proved to be in live memory
	}
}
