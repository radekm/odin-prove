package copies_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

Buffer :: struct {
	bytes: []u8,
}

table: [2]^Node

from_freed :: proc(to, from: []u8, a: Allocator) {
	delete(from, a)
	copy(to, from) // ERROR: elements of `from` aren't proved to be in live memory
}

to_freed :: proc(to: []u8, from: string, a: Allocator) {
	delete(to, a)
	copy(to, from) // ERROR: elements of `to` aren't proved to be in live memory
}

string_of_freed :: proc(bytes: []u8, a: Allocator) -> bool {
	s := string(bytes)
	delete(bytes, a)
	return s == "x" // ERROR: `s` isn't proved to be in live memory
}

freed_twice :: proc(bytes: []u8, a: Allocator) {
	delete(string(bytes), a)
	delete(bytes, a) // ERROR: `delete(bytes, a)` needs `owns bytes from a`
}

freed_part :: proc(bytes: []u8, a: Allocator) {
	delete(string(bytes[:1]), a) // ERROR: needs `owns bytes[:1] from a`
}

to_live :: proc(to, from: []^Node) {
	copy(to, from) // ERROR: elements of `to` are in memory which the caller only keeps live
}

to_arena :: proc(to, from: []^Node, a: Allocator) {
	copy(to, from) // ERROR: elements of `to` are in memory from `a`
}

to_global :: proc(from: []^Node) {
	copy(table[:], from) // ERROR: elements of `table[:]` are in a global variable
}

use_copied :: proc(a: Allocator) -> int {
	n := new(Node, a)
	if n == nil {
		return 0
	}
	from := [1]^Node{n}
	to: [2]^Node
	count := copy(to[:], from[:])
	free(n, a)
	if to[0] != nil {
		_ = to[0].next // ERROR: `to[0].next` isn't proved to be in live memory
	}
	return count
}

count :: proc(p: ^int, xs: []int, a: Allocator) {
	ys: [3]int
	if copy(ys[:], xs) != 0 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
}

empty :: proc(p: ^int, xs: []int, a: Allocator) {
	ys: [3]int
	copy(ys[:], xs)
	if xs == nil {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
}

borrowed :: proc(a: Allocator) {
	xs := make([]^Node, 2, a)
	n := first(xs)
	ys: [2]^Node
	copy(xs, ys[:])
	if n != nil {
		n = n.next // ERROR: `n.next` isn't proved to be in live memory
	}
	delete(xs, a)
}

first :: proc(xs: []^Node) -> ^Node {
	return xs[0] if len(xs) > 0 else nil
}

lose :: proc(buffer: ^Buffer, a: Allocator) -> int {
	delete(buffer.bytes, a)
	buffer.bytes = make([]u8, 3, a)
	return 0
}

read_again :: proc(buffer: ^Buffer, a: Allocator) -> u8 {
	return string(buffer.bytes)[lose(buffer, a)] // ERROR: `buffer.bytes` may be changed by the call in its index
}

cast_again :: proc(buffer: ^Buffer, a: Allocator) -> int {
	return len((cast(string)buffer.bytes[:])[lose(buffer, a):]) // ERROR: `buffer.bytes` may be changed by the call in its index
}

transmuted_again :: proc(buffer: ^Buffer, a: Allocator) -> int {
	return len((transmute(string)buffer.bytes)[lose(buffer, a):]) // ERROR: `buffer.bytes` may be changed by the call in its index
}

conversions :: proc(s: string, numbers: []int) {
	_ = transmute([]u8)s // ERROR: conversion from type `string` to `[]u8` isn't supported yet
	_ = transmute(string)numbers // ERROR: conversion from type `[]int` to `string` isn't supported yet
}
