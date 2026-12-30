package numbers_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Small :: enum u8 {
	A,
	B,
}

other: Node
pointer := (^Node)(&other) // ERROR: call in a value of a global variable isn't supported yet
cast_pointer := cast(^[9]Node)&other // ERROR: `cast` in a value of a global variable isn't supported yet
auto_pointer: rawptr = auto_cast &other // ERROR: `cast` in a value of a global variable isn't supported yet

// 256 becomes 0.
truncated :: proc(p: ^Node, x: int, a: Allocator) {
	if u8(x) == 0 {
		free(p, a)
	}
	if x != 0 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

// -1 becomes the largest number.
negative :: proc(p: ^Node, x: i32, a: Allocator) {
	if u64(x) > 9 {
		free(p, a)
	}
	if x < 0 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

transmuted :: proc(p: ^Node, x: u32, a: Allocator) {
	if transmute(i32)x < 0 {
		free(p, a)
	}
	if x > 9 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

to_enumeration :: proc(p: ^Node, x: int, a: Allocator) {
	if Small(x) == .A {
		free(p, a)
	}
	if x != 0 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

// It depends on the target.
to_int :: proc(p: ^Node, x: i64, a: Allocator) {
	if int(x) == 0 {
		free(p, a)
	}
	if x != 0 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

largest_int :: proc(p: ^Node, a: Allocator) {
	if max(int) > 2147483647 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
}

rounded :: proc(p: ^Node, a: Allocator) {
	x: f32 = 16777217
	if int(x) != 16777217 {
		free(p, a)
	}
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

minimum :: proc(p: ^Node, x, y: int, a: Allocator) {
	if min(x, y) == x {
		free(p, a)
	}
	if max(x, y) == x {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

// NaN isn't equal to itself.
not_a_number :: proc(p: ^Node, x, y: f32, a: Allocator) {
	z := min(x, y)
	if z == x {
		free(p, a)
	}
	if z == y {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
}

evaluated :: proc(p: ^Node, a: Allocator) -> int {
	return min(p.value, int(free_node(p, a)), p.value) // ERROR: `p.value` isn't proved to be in live memory
}

free_node :: proc(p: ^Node, a: Allocator) -> i64 {
	free(p, a)
	return 1
}

outside :: proc(xs: [4]int, i: int, j: u8) -> int {
	if i < 0 {
		return xs[max(i, 4)] // ERROR: `xs[max(i, 4)]` is always out of bounds
	}
	if j < 9 {
		return 0
	}
	return xs[int(j)] // ERROR: `xs[int(j)]` is always out of bounds
}

unsupported :: proc(p: ^Node, x: u8, name: string) {
	_ = uintptr(p) // ERROR: conversion from type `^Node` to `uintptr` isn't supported yet: `uintptr(p)`
	_ = transmute(bool)x // ERROR: conversion from type `u8` to `bool` isn't supported yet
	_ = min(name, "a") // ERROR: `min` of type `string` isn't supported yet
	_ = transmute([]u8)name // ERROR: conversion from type `string` to `[]u8` isn't supported yet
	bytes: [2]u8 = auto_cast x // ERROR: conversion from type `u8` to `[2]u8` isn't supported yet
	_ = bytes
}
