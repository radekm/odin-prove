package arithmetic

LIMIT :: 32

// The result is exact when it fits in the type.
add :: proc(x, y: int) -> int {
	return x + y
}

subtract :: proc(xs: []int, x: int) -> int {
	rest := len(xs) - x
	return rest
}

// It isn't known how large `int` is, but the sum is at most `len(xs)`.
in_length :: proc(xs: []int, x, y: int) -> int {
	rest := len(xs) - x
	if y > rest {
		return 0
	}
	return x + y
}

next :: proc(xs: []int, x: int) -> int {
	if x < len(xs) {
		return x + 1
	}
	return len(xs)
}

unsigned :: proc(x, y: u8) -> u8 {
	return x - y
}

constants :: proc(x: int) -> int {
	if x < LIMIT - 1 {
		return x + 2 - 1
	}
	return 0
}

// The same operation has the same result, even when it isn't exact.
same :: proc(x, y: int) -> (a, b: int) {
	a = x * y + x
	b = x * y + x
	return
}

same_assignment :: proc(x, y: int) -> (a, b: int) {
	a = x % y
	b = x
	b %= y
	return
}

// The second one is known to be exact.
exact_later :: proc(x: int) -> (a, b: int) {
	a = x + 5
	if x < 100 && x > 0 {
		b = x + 5
		return
	}
	return a, a
}
