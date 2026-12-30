package numbers

import "base:runtime"

Allocator :: runtime.Allocator

Kind :: enum u8 {
	A,
	B,
}

Index :: distinct int

Node :: struct {
	value: int,
	small: u8,
}

LIMIT :: 5

converted := u8(LIMIT) + u8(len("text"))
smallest := min(i32(LIMIT), 3)

// Conversions to a type which contains all values keep the value, so `p` is freed only once.
widened :: proc(p: ^Node, x: u8, a: Allocator) {
	if x == 0 {
		free(p, a)
	}
	if int(x) != 0 && i64(x) != 0 && cast(rune)x != 0 && u128(x) != 0 && i128(x) != 0 {
		free(p, a)
	}
}

enumerations :: proc(p: ^Node, kind: Kind, a: Allocator) {
	if kind == .A {
		free(p, a)
	}
	if int(kind) != 0 && u8(kind) != 0 {
		free(p, a)
	}
	_ = Kind(3)
}

// `int` can have only 32 bits, but it always contains these.
to_int :: proc(p: ^Node, x: i32, a: Allocator) {
	i := int(x)
	if i == 1 {
		free(p, a)
	}
	if x != 1 {
		free(p, a)
	}
}

same_type :: proc(p: ^Node, x: int, a: Allocator) {
	if Index(x) == 1 {
		free(p, a)
	}
	if transmute(Index)x != 1 && int(Index(x)) != 1 {
		free(p, a)
	}
}

constants :: proc(p: ^Node, a: Allocator) {
	if u8(LIMIT) != 5 || int(Kind.B) != 1 || i32(max(u8)) != 255 || min(i8) != -128 || min(uint) != 0 {
		p.value = 1
		free(p, a)
	}
	if max(i64) != 9223372036854775807 || min(i128) >= -170141183460469231731687303715884105727 {
		free(p, a)
	}
	free(p, a)
}

booleans :: proc(p: ^Node, x: bool, a: Allocator) {
	if b32(x) {
		free(p, a)
	}
	if !bool(b8(x)) {
		free(p, a)
	}
}

// Nothing is known about these values.
others :: proc(n: ^Node, x: int, f: f32) -> (sum: int) {
	small: u8 = auto_cast x
	n.small = auto_cast n.value
	sum = int(f) + int(f64(f)) + int(small) + int(true) + int(transmute(u32)f)
	if bool(x) {
		sum += int(max(f, 1, 2.5)) + int(min(Kind)) + int(f + max(f32)) + int(uint(x)) + int(max(int))
	}
	return
}

smaller :: proc(p: ^Node, x, y: int, a: Allocator) {
	z := min(x, y)
	if z > x || z > y || z != x && z != y {
		free(p, a)
	}
	if min(1, 2) != 1 || min(LIMIT, 7, 3) != 3 || min(x, 3) > 3 || min(x, y, 3) > y {
		free(p, a)
	}
	free(p, a)
}

larger :: proc(p: ^Node, x, y: int, a: Allocator) {
	z := max(x, y)
	if z < x || z < y || z != x && z != y {
		free(p, a)
	}
	if max(1, 2) != 2 || max(LIMIT, 7, 3) != 7 || max(x, 3) < 3 || max(3, x, y) < x {
		free(p, a)
	}
	free(p, a)
}

index :: proc(xs: []int, i: int) -> int {
	return xs[u8(i)] + xs[min(i, len(xs) - 1)] + xs[max(i, 0):][0]
}
