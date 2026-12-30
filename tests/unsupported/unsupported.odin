package unsupported

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Base :: struct {
	next: ^Node,
}
Node :: struct {
	using base: ^Base,
	value:      int,
}
Overlapping :: struct #raw_union {
	a: ^int,
	b: int,
}

Empty :: struct {}

Kind :: enum {
	A,
	B,
}

Pair :: struct {
	a, b:  int,
	empty: Empty,
}

global: ^Node
number := 5
initialized := pure() // ERROR: call in a value of a global variable
callback := proc() {} // ERROR: procedure without a name

pure :: proc "contextless" () -> int {
	return 1
}

globals :: proc() {
	initialized = 1 // ERROR: this global variable isn't supported yet: `initialized`
	global = nil
}

promoted_field :: proc(n: ^Node) -> ^Node {
	return n.next // ERROR: field of type `^Node` isn't supported yet: `n.next`
}

raw_union :: proc(o: ^Overlapping) -> ^int {
	return o.a // ERROR: field of type `^Overlapping` isn't supported yet
}

pointers :: proc(xs: []int, p: rawptr) {
	pair: Pair
	x := 1
	q := &pair.empty // ERROR: address of a value with type `Empty` isn't supported yet: `&pair.empty`
	empty: []Empty
	r := &empty[0] // ERROR: elements with type `Empty` aren't supported yet: `empty[0]`
	pointer_to_slice: ^[]int
	y := pointer_to_slice[0] // ERROR: elements of type `^[]int` aren't supported yet: `pointer_to_slice[0]`
	n := (^Node)(p) // ERROR: call isn't supported yet: `(^Node)(p)`
	m := cast(^Node)p // ERROR: conversion from type `rawptr` to `^Node` isn't supported yet
	_, _, _, _, _ = q, r, y, n, m
}

uninitialized :: proc() {
	n: ^Node = --- // ERROR: expression isn't supported yet: `---`
	n.value = 1
}

control_flow :: proc(x: int, xs: []int, u: union {int}, pair: Pair) {
	defer x_is_used(x) // ERROR: `x_is_used` has no contract
	switch n in u { // ERROR: statement isn't supported yet: `switch n in u { ...`
	case int:
	}
	label: switch pair { // ERROR: `switch` over type `Pair` isn't supported yet
	case {}: // ERROR: `case` of type `Pair` isn't supported yet
	}
	when ODIN_DEBUG { // ERROR: statement isn't supported yet
	}
	#reverse for y in xs { // ERROR: only `for` through numbers, slices and arrays is supported yet
		_ = y
	}
	for c in "text" { // ERROR: only `for` through numbers, slices and arrays is supported yet
		_ = c
	}
	empty: []Empty
	for &e in empty { // ERROR: elements with type `Empty` aren't supported yet
		_ = e
	}
	@(static) z: int // ERROR: statement isn't supported yet
	_ = z
}

x_is_used :: proc(x: int) {
}

arrays :: proc(by_kind: [Kind]int, vector: [3]f32) {
	_ = by_kind[.A] // ERROR: elements of type `[Kind]int` aren't supported yet: `by_kind[.A]`
	_ = vector.x // ERROR: field of type `[3]f32` isn't supported yet
	names: [2]string
	same := names == {"a", "b"} // ERROR: operation on types `[2]string` and `[2]string` isn't supported yet
	also_same := names == names // ERROR: operation on types `[2]string` and `[2]string` isn't supported yet
	nothing: [0]int
	part := nothing[:] // ERROR: address of a value with type `[0]int` isn't supported yet
	_, _, _ = same, also_same, part
}

literals :: proc(a: Allocator) {
	Counts :: struct {
		using _:    struct {
			first: int,
		},
		using base: Base,
		by_kind:    [Kind]int,
		names:      []string,
	}
	n := &Node{value = 1} // ERROR: this address isn't supported yet: `&Node{value = 1}`
	names := []string{"a"} // ERROR: literal of type `[]string` isn't supported yet
	by_kind := [Kind]int{.A = 1, .B = 2} // ERROR: expression isn't supported yet
	no_name := Counts{first = 1} // ERROR: field of type `Counts` isn't supported yet: `first = 1`
	promoted := Counts{next = nil} // ERROR: field of type `Counts` isn't supported yet: `next = nil`
	unknown := Counts{by_kind = {}} // ERROR: literal of type `[Kind]int` isn't supported yet: `{}`
	inner := Counts{names = {"a"}} // ERROR: literal of type `[]string` isn't supported yet: `{"a"}`
	anonymous := struct{x: int}{1} // ERROR: expression isn't supported yet
	kinds: bit_set[Kind] = {.A} // ERROR: literal of type `bit_set[Kind]` isn't supported yet: `{.A}`
	allocator := Allocator{data = nil} // ERROR: literal of type `Allocator` isn't supported yet
	conditional: Pair = {} if ODIN_DEBUG else {a = 1} // ERROR: expression isn't supported yet
	_, _, _, _, _, _ = n, names, by_kind, no_name, promoted, unknown
	_, _, _, _, _ = inner, anonymous, kinds, allocator, conditional
}

no_allocator :: proc() {
	n, _ := new(int, {}) // UNPROVED: allocator `{}`, which isn't a parameter, isn't supported yet
	_ = n
}

calls :: proc(f: proc(), a: Allocator, s: string) {
	f() // ERROR: call isn't supported yet
	x_is_used(1) // ERROR: `x_is_used` has no contract
	n := new(Node) // ERROR: argument `allocator` must be passed explicitly
	xs := make([dynamic]int, 3, a) // ERROR: has no contract
	maps := make([]map[int]int, 3, a) // ERROR: allocating this type isn't supported yet
	empty := make([]Empty, 3, a) // ERROR: elements with type `Empty` aren't supported yet
	ys := make([]int, 3) // ERROR: argument `allocator` must be passed explicitly
	t := strings.to_upper(s, a) // ERROR: `strings.to_upper` has no contract
	_ = strings.clone(s) // ERROR: argument `allocator` must be passed explicitly // UNPROVED: `strings.clone` is trusted
	_, _, _, _, _, _ = n, xs, t, maps, empty, ys
}

generic :: proc(x: $T) -> T { // ERROR: generic procedures aren't supported yet
	return x
}

without_bounds_checks :: proc(xs: []int, i: int) -> int #no_bounds_check { // ERROR: `#no_bounds_check` isn't supported yet
	return xs[i]
}

without_some_bounds_checks :: proc(xs: []int, i: int) {
	#no_bounds_check { // ERROR: `#no_bounds_check` isn't supported yet
		xs[i] = 1
	}
	#no_bounds_check xs[i] = 1 // ERROR: `#no_bounds_check` isn't supported yet
}

anonymous :: proc() {
	f := proc() {} // ERROR: procedure without a name isn't supported yet
	_ = f
}

variadic :: proc(xs: ..int) { // ERROR: parameter isn't supported yet
}

lanes :: proc(xs: [4]int) {
	#unroll(4) for x, i, lane in xs { // ERROR: only `for` through numbers, slices and arrays is supported yet
		_, _, _ = x, i, lane
	}
}
