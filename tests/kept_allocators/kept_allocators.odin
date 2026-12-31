package kept_allocators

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

push_many :: proc(xs: ^[dynamic]int) {
	for i in 0 ..< 3 {
		push(xs, i)
	}
	for _ in 0 ..< 3 {
		append(xs, 1)
	}
}

numbers :: proc(a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	push(&xs, 1)
	push_many(&xs)
	return xs
}

with_length :: proc(a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, 3, a)
	push(&xs, 1)
	return xs
}

zero_value :: proc() -> (xs: [dynamic]int) {
	push(&xs, 1)
	push_many(&xs)
	return
}

maybe_push :: proc(xs: ^[dynamic]int) {
	if xs != nil {
		push(xs, 1)
	}
}

use_maybe_push :: proc(a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	maybe_push(&xs)
	return xs
}

// The other arena can be reset.
keep_after_reset :: proc(a, scratch: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	push(&xs, 1)
	free_all(scratch)
	push(&xs, 1)
	return xs
}

text :: proc(b: [dynamic]u8) -> string {
	return string(b[:])
}

return_text :: proc(name: string, a: Allocator) -> string {
	b := make([dynamic]u8, a)
	append(&b, name)
	return text(b)
}

return_part :: proc(name: string, a: Allocator) -> string {
	b := make([dynamic]u8, 1, a)
	append(&b, name)
	return text(b)[1:]
}

store_text :: proc(n: ^Node, a: Allocator) {
	b := make([dynamic]u8, 1, a)
	n.name = text(b)
}

last :: proc(first: ^Node) -> ^Node {
	if first == nil || first.next == nil {
		return first
	}
	return last(first.next)
}

// Both nodes are moved to the arena, even though just one of them is returned.
return_last :: proc(a: Allocator) -> ^Node {
	first := new(Node, a)
	second := new(Node, a)
	if first == nil {
		return nil
	}
	first.next = second
	res := last(first)
	return res
}
