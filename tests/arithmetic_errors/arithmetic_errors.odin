package arithmetic_errors

// It can overflow.
add :: proc(x, y: int) -> int {
	return x + y // ERROR: `return > x` isn't proved
}

increment :: proc(x: int) -> int {
	return x + 1 // ERROR: `return > x` isn't proved
}

// `int` can have only 32 bits.
large :: proc(x: int) -> int {
	return x + 1 // ERROR: `return > x` isn't proved
}

small :: proc(x, y: u8) -> u8 {
	return x + y // ERROR: `return >= x` isn't proved
}

unsigned :: proc(x, y: uint) -> uint {
	return x - y // ERROR: `return <= x` isn't proved
}

// A length isn't a limit for other types.
other_type :: proc(xs: []int, x: i32, y: i32) -> i32 {
	return x + y // ERROR: `return >= x` isn't proved
}

different :: proc(x, y: int) -> (a, b: int) {
	a = x * y
	b = y * 2
	return // ERROR: `a == b` isn't proved
}

different_order :: proc(x, y: int) -> (a, b: int) {
	a = x / y
	b = y / x
	return // ERROR: `a == b` isn't proved
}

different_operator :: proc(x, y: int) -> (a, b: int) {
	a = x / y
	b = x % y
	return // ERROR: `a == b` isn't proved
}

// 250 + 200 doesn't fit in `u8`, so the results differ.
different_type :: proc(x: u8) -> (is_same: bool) {
	a := int(x) * 2
	b := x * 2
	return a == int(b) // ERROR: `is_same` isn't proved
}

different_operand :: proc(x, y: int) -> (a, b: int) {
	a = x / y
	b = x / 2
	return // ERROR: `a == b` isn't proved
}
