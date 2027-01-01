package generic_errors

import "base:runtime"

Allocator :: runtime.Allocator

Item :: struct {
	link: ^int,
}

// The branch of `when` depends on the type.
release :: proc(x: $T, a: Allocator) {
	when size_of(T) == size_of(rawptr) {
		free(x, a)
		free(x, a) // ERROR: `owns x from a`
	} else {
		delete(x, a)
	}
}

use_release :: proc(x: ^int, a: Allocator) {
	release(x, a); _ = x^ // ERROR: `x^` isn't proved to be in live memory
}

use_release_twice :: proc(xs: []int, a: Allocator) {
	release(xs, a)
	release(xs, a) // ERROR: `release` requires `owns x from a`
}

// It's wrong for all types, but it's reported once.
read_freed :: proc(x: ^$T, a: Allocator) -> T {
	free(x, a)
	return x^ // ERROR: isn't proved to be in live memory
}

use_read_freed :: proc(x: ^int, y: ^string, a: Allocator) {
	_ = read_freed(x, a)
	_ = read_freed(y, a)
}

// Only strings have a pointer which needs to be `in a`.
store :: proc(x: $T, a: Allocator) -> ^T {
	p := new(T, a)
	if p != nil {
		p^ = x
	}
	return p
}

use_store :: proc(s: string, a: Allocator) {
	_ = store(1, a)
	_ = store(s, a) // ERROR: `store` requires `x in a`
}

store_unknown :: proc(x: $T, a: Allocator) -> ^T {
	p := new(T, a)
	if p != nil {
		p^ = x
	}
	return p // ERROR: `x in a` isn't proved
}

use_store_unknown :: proc(s: string, a: Allocator) {
	_ = store_unknown(1, a)
	_ = store_unknown(s, a)
}

// Numbers aren't borrowed from the memory in which they were.
first :: proc(xs: []$T) -> T {
	return xs[0]
}

use_first :: proc(xs: []int, ys: []string, a, b: Allocator) -> int {
	x, y := first(xs), first(ys)
	delete(xs, a)
	delete(ys, a)
	return x + len(y)
}

use_first_string :: proc(xs: []string, a: Allocator) {
	x := first(xs)
	delete(xs[0], a)
	_ = x == "a" // ERROR: `x` isn't proved
}

// Both structures have the same definition.
Left :: struct {
	p: ^int,
}

Right :: struct {
	p: ^int,
}

free_left :: proc(x: ^$T, a: Allocator) {
	when T == Left {
		free(x, a)
	}
	free(x, a) // ERROR: with T = Left
}

use_free_left :: proc(x: ^Right, y: ^Left, a: Allocator) {
	free_left(x, a)
	free_left(y, a)
}

nested :: proc(x: ^$T, a: Allocator) {
	inner :: proc(x: ^T, a: Allocator) {
		free(x, a)
		_ = x^ // ERROR: isn't proved to be in live memory
	}
	for _ in 0 ..< 2 {
		inner(x, a) // ERROR: `nested.inner` requires `owns x from a`
	}
}

use_nested :: proc(x: ^int, a: Allocator) {
	nested(x, a)
}

// Types and numbers decide too, when no parameter has a different type.
free_twice :: proc(x: ^int, a: Allocator, $T: typeid, $N: int) {
	free(x, a)
	when size_of(T) == 1 {
		free(x, a) // ERROR: with T = u8, N = 1
	} else when N == 2 {
		free(x, a) // ERROR: with T = int, N = 2
	}
}

use_free_twice :: proc(x, y, z: ^int, a: Allocator) {
	free_twice(x, a, int, 1)
	free_twice(y, a, u8, 1)
	free_twice(z, a, int, 2)
}

// The export shortens long strings, these look the same there.
ONCE :: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa1aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
TWICE :: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

free_by_name :: proc(x: ^int, a: Allocator, $S: string) {
	free(x, a)
	when S == TWICE {
		free(x, a) // ERROR: `owns x from a`, which isn't proved
	}
}

use_free_by_name :: proc(x, y: ^int, a: Allocator) {
	free_by_name(x, a, ONCE)
	free_by_name(y, a, TWICE)
}

// The branch is chosen also outside of generic procedures.
free_in_when :: proc(x: ^int, a: Allocator) {
	when true {
		free(x, a)
	} else {
		x^ = 1
	}
	x^ = 1 // ERROR: isn't proved to be in live memory
}
