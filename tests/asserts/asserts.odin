package asserts

import "base:runtime"

get :: proc(xs: []int, i: int) -> int #no_bounds_check {
	assert(0 <= i && i < len(xs))
	return xs[i]
}

get_named :: proc(xs: []int, i: int, loc := #caller_location) -> int #no_bounds_check {
	assert(condition = i >= 0, loc = loc)
	ensure(i < len(xs), "the index is too large")
	return xs[i]
}

get_contextless :: proc "contextless" (xs: []int, i: int) -> int #no_bounds_check {
	assert_contextless(i >= 0)
	ensure_contextless(i < len(xs))
	return xs[i]
}

get_checked_by_runtime :: proc(xs: []int, i: int, loc := #caller_location) -> int #no_bounds_check {
	runtime.bounds_check_error_loc(loc, i, len(xs)) // UNPROVED: the contract of `runtime.bounds_check_error_loc` is trusted
	return xs[i]
}

get_next :: proc(xs: []int, i: int, loc := #caller_location) -> int #no_bounds_check {
	runtime.bounds_check_error_loc(loc, i + 1, len(xs))
	return xs[i + 1]
}

Kind :: enum {
	First,
	Second,
}

// The program should never get to `assert(false)`, so it isn't an error that it always fails.
unreachable_place :: proc(kind: Kind, p: ^int) -> int {
	q: ^int
	switch kind {
	case .First:
		q = p
	case .Second:
		q = p
	case:
		assert(false, "unknown kind")
		free(p)
	}
	if kind != .First && kind != .Second {
		assert(false)
	}
	return q^
}

check_pointer :: proc(p: ^int) -> int {
	assert(p != nil)
	return p^
}

// `assert` changes no memory, so `n` stays the same.
in_loop :: proc(xs: ^[4]int) #no_bounds_check {
	n := 3
	p := &n
	for i in 0 ..< 3 {
		assert(i >= 0)
		if xs[p^] == i {
			return
		}
	}
}

index :: proc(i: int) -> int {
	assert(i >= 0)
	return i
}

use_index :: proc(xs: ^[4]int, i: int) -> int #no_bounds_check {
	n := index(i)
	return xs[n] if n < 4 else 0
}
