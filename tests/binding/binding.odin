package binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	other: Other,
}
Other :: struct {
	value: int,
}

outer :: proc(first: ^Node, a: Allocator) -> (last: ^Node) {
	Node :: distinct int
	inner :: proc(n: ^Other, a: Allocator) {
		free(n, a)
	}
	_ = Node(1) // ERROR: conversion from type `untyped integer` to `Node` isn't supported yet
	inner(nil, a)
	return first
}

loops :: proc(first: ^Other, xs: []^Other, a: Allocator) -> int {
	first := first
	named: for i := 0; i < 3; i += 1 {
		for x in xs {
			first = x
			continue named
		}
	}
	{
		hidden := first
		_ = hidden
	}
	for first != nil {
		break
	}
	return 1
}

ambiguous_field :: proc(n: ^Node) -> ^Node {
	return n.next // ERROR: field of type `^Node` isn't supported yet
}

Big :: struct {
	a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q: ^Other,
	r:                                                 [size_of(u16)]^Other,
}
many_fields :: proc(big: ^Big) -> ^Other {
	return big.q
}

two_results :: proc() -> (int, int) {
	return 1, 2
}

live_sources :: proc(first, second: ^Other, a: Allocator) -> ^Other {
	return second
}

unknown_live_source :: proc(first: ^Other) -> ^Other {
	return first
}

live_sources_in_loop :: proc(first: ^Other, a: Allocator) {
	n := first
	for n != nil {
		n = nil
	}
}

unnamed_result :: proc(first: ^Other) -> ^Other {
	for {
	}
}

trusted_one :: proc(o: ^Other, a: Allocator) {
	when ODIN_DEBUG {
	}
}

main :: proc() {
}

@(init)
at_start :: proc "contextless" () {
}

foreign {
	external :: proc(p: rawptr) ---
}

arrays :: proc(large: ^[4]int, small: ^[2]int, both: [2]^[2]int) {
}

Color :: enum {
	Red,
	Green,
}

enumerations :: proc(x, y: Color, i: int) {
}
