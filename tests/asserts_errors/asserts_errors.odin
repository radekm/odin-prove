package asserts_errors

always_fails :: proc(i: int) {
	if i > 0 {
		assert(i < 1) // ERROR: `assert(i < 1)` always fails
	}
}

always_fails_named :: proc(i: int) {
	if i > 0 {
		ensure(condition = i < 1, message = "wrong") // ERROR: `ensure(condition = i < 1, message = "wrong")` always fails
	}
}

// It's in code which the program can't reach.
never_reached :: proc(i: int) {
	if i > 0 && i < 1 {
		assert(i > 1)
	}
}

other_condition :: proc(xs: []int, i: int) -> int #no_bounds_check {
	assert(i < len(xs))
	return xs[i] // ERROR: `xs[i]` isn't proved to be in bounds
}

other_branch :: proc(p: ^int, is_freed: bool) -> int {
	if is_freed {
		free(p)
	}
	assert(!is_freed || p == nil)
	return p^
}

other_branch_missing :: proc(p: ^int, is_freed: bool) -> int {
	if is_freed {
		free(p)
	}
	assert(is_freed)
	return p^ // ERROR: `p^` isn't proved to be in live memory
}
