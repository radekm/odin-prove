package generic_structures_binding

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

Ring :: struct($N: int, $T: typeid) {
	items: [N]T,
}

Color :: enum {
	Red,
	Green,
}

Colored :: struct($C: Color) {
	count: int,
}

uses_values :: proc(n: ^Node(int), m: ^Node([]int), a: Allocator) {
}

uses_endless :: proc(n: ^Node(string), a: Allocator) {
}

uses_unguarded :: proc(n: ^Node(string), a: Allocator) {
}

uses_rings :: proc(ring: ^Ring(3, int), other: ^Ring(4, string), a: Allocator) {
}

uses_arena :: proc(ns: []^Node(int), a: Allocator) {
}

generic :: proc(n: ^Node($T), x: T, a: Allocator) {
}

use :: proc(n: ^Node(int), m: ^Node(u8), colored: ^Colored(.Red), a: Allocator) {
	generic(n, 1, a)
	generic(m, 1, a)
	colored.count = 1
}
