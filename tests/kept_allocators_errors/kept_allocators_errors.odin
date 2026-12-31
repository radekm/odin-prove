package kept_allocators_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	name:  string,
	next:  ^Node,
}

push :: proc(xs: ^[dynamic]int, x: int) {
	append(xs, x)
}

change :: proc(xs: ^[dynamic]int, a: Allocator) {
	delete(xs^)
	xs^ = make([dynamic]int, a)
} // ERROR: isn't proved that `xs^` still uses the same allocator

push_with_context :: proc(xs: ^[dynamic]int, a: Allocator) {
	context.allocator = a
	append(xs, 1)
} // ERROR: isn't proved that `xs^` still uses the same allocator

remove_allocator :: proc(xs: ^[dynamic]int) {
	delete(xs^)
	xs^ = nil
} // ERROR: isn't proved that `xs^` still uses the same allocator

change_in_loop :: proc(a, b: Allocator) {
	xs := make([dynamic]int, a)
	for _ in 0 ..< 3 { // ERROR: isn't proved that `xs` still uses the same allocator
		delete(xs)
		xs = make([dynamic]int, b)
	}
}

change_known :: proc(xs: ^[dynamic]int, a: Allocator) {
	delete(xs^)
	xs^ = make([dynamic]int, a)
}

use_changed :: proc(a, b: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	change_known(&xs, b)
	return xs // ERROR: isn't proved that `return` uses allocator `a`
}

wrong_context :: proc(a: Allocator) -> (xs: [dynamic]int) {
	push(&xs, 1)
	return // ERROR: isn't proved that `xs` uses allocator `a`
}

// `push` may leave the array without an allocator.
other_context :: proc(a: Allocator) -> (xs: [dynamic]int) {
	context.allocator = a
	push(&xs, 1)
	return // ERROR: isn't proved that `xs` uses allocator `a`
}

after_reset :: proc(scratch: Allocator) {
	xs := make([dynamic]int, scratch)
	push(&xs, 1)
	free_all(scratch)
	push(&xs, 1) // ERROR: but `owns xs` isn't proved
}

text :: proc(b: [dynamic]u8) -> string {
	return string(b[:])
}

one_of :: proc(x, y: string) -> string {
	return x if len(x) > 1 else y
}

wrong_arena :: proc(a, b: Allocator) -> string {
	xs := make([dynamic]u8, 3, b)
	return text(xs) // ERROR: `? in a` isn't proved
}

borrowed_from_parameter :: proc(name: string, a: Allocator) -> string {
	xs := make([dynamic]u8, 3, a)
	return one_of(text(xs), name) // ERROR: `? in a` isn't proved
}

two_arenas :: proc(a, b: Allocator) -> string {
	xs := make([dynamic]u8, 3, a)
	ys := make([dynamic]u8, 3, b)
	return one_of(text(xs), text(ys)) // ERROR: `? in a` isn't proved
}

delete_moved :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]u8, 3, a)
	n.name = text(xs)
	delete(xs) // ERROR: `delete(xs)` needs `owns xs`, which isn't proved
}

local_variable :: proc(n: ^Node, a: Allocator) {
	local: Node
	n.next = same(&local) // ERROR: `n.next` is in memory from `a`, so it can contain only pointers `in a`
}

same :: proc(n: ^Node) -> ^Node {
	return n
}

// The second node would have to be moved too.
other_pointers :: proc(a, b: Allocator) -> ^Node {
	n := new(Node, a)
	m := new(Node, b)
	if n == nil || m == nil {
		return nil
	}
	n.next = m
	return same(n) // ERROR: `? in a` isn't proved
}

// The array could have no allocator and the new one is different.
new_context :: proc(xs: ^[dynamic]int, a: Allocator) {
	context.allocator = a
	push(xs, 1)
} // ERROR: isn't proved that `xs^` uses allocator `context.allocator`

unknown_empty :: proc(xs: ^[dynamic]int) {
	push(xs, 1)
} // ERROR: isn't proved that `xs^` uses allocator `context.allocator`

// Both arrays are moved to the arena.
delete_other_source :: proc(n: ^Node, is_first: bool, a: Allocator) {
	xs := make([dynamic]u8, 3, a)
	ys := make([dynamic]u8, 3, a)
	n.name = one_of(text(xs), text(ys))
	if is_first {
		delete(xs) // ERROR: `delete(xs)` needs `owns xs`, which isn't proved
	}
	delete(ys) // ERROR: `delete(ys)` needs `owns ys`, which isn't proved
}
