package odin_prove

import "core:os"
import "core:testing"

@(test)
test_simplification :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	s := new(Solver) // no process is needed
	reset_solver(s)

	a, b := make_symbol(s, .Bool), make_symbol(s, .Bool)
	x, y := make_symbol(s, .Int), make_symbol(s, .Int)
	one, two := make_integer(s, 1), make_integer(s, 2)
	testing.expect(t, a != b && x != y)
	testing.expect_value(t, make_integer(s, 1), one)

	testing.expect_value(t, make_not(s, TRUE), FALSE)
	testing.expect_value(t, make_not(s, FALSE), TRUE)
	testing.expect_value(t, make_not(s, make_not(s, a)), a)

	testing.expect_value(t, make_and(s, a, b), make_and(s, b, a))
	testing.expect_value(t, make_and(s, a, TRUE), a)
	testing.expect_value(t, make_and(s, TRUE, a), a)
	testing.expect_value(t, make_and(s, a, a), a)
	testing.expect_value(t, make_and(s, a, FALSE), FALSE)
	testing.expect_value(t, make_and(s, make_not(s, a), a), FALSE)
	testing.expect_value(t, make_or(s, a, FALSE), a)
	testing.expect_value(t, make_or(s, a, TRUE), TRUE)
	testing.expect_value(t, make_or(s, a, make_not(s, a)), TRUE)

	testing.expect_value(t, make_equal(s, x, y), make_equal(s, y, x))
	testing.expect_value(t, make_equal(s, x, x), TRUE)
	testing.expect_value(t, make_equal(s, one, two), FALSE)
	testing.expect_value(t, make_equal(s, a, TRUE), a)
	testing.expect_value(t, make_equal(s, FALSE, a), make_not(s, a))
	testing.expect_value(t, make_equal(s, TRUE, FALSE), FALSE)

	testing.expect_value(t, make_less(s, x, x), FALSE)
	testing.expect_value(t, make_less(s, one, two), TRUE)
	testing.expect_value(t, make_less(s, two, one), FALSE)
	testing.expect(t, make_less(s, x, y) != make_less(s, y, x))

	zero, x_plus_one := make_integer(s, 0), make_add(s, x, one)
	testing.expect_value(t, make_add(s, one, one), two)
	testing.expect_value(t, make_add(s, x, zero), x)
	testing.expect_value(t, make_add(s, x, y), make_add(s, y, x))
	testing.expect_value(t, make_add(s, x_plus_one, one), make_add(s, two, x))
	testing.expect_value(t, make_subtract(s, x_plus_one, one), x)
	testing.expect_value(t, make_subtract(s, x_plus_one, x), one)
	testing.expect_value(t, make_subtract(s, make_add(s, y, one), x_plus_one), make_subtract(s, y, x))

	rewind_symbols(s)
	testing.expect_value(t, make_symbol(s, .Bool), a)
	testing.expect_value(t, make_symbol(s, .Bool), b)
	testing.expect_value(t, make_symbol(s, .Int), x)
}

@(test)
test_prove :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	s, ok := start_solver()
	if !testing.expect(t, ok) {
		return
	}
	defer stop_solver(s)

	// The second round checks that nothing is left after a reset.
	for _ in 0 ..< 2 {
		reset_solver(s)
		null := make_integer(s, 0)
		x, y, z := make_symbol(s, .Int), make_symbol(s, .Int), make_symbol(s, .Int)
		x_is_y, y_is_z, x_is_z := make_equal(s, x, y), make_equal(s, y, z), make_equal(s, x, z)
		testing.expect_value(t, prove(s, {x_is_y, y_is_z}, x_is_z), Answer.Proved)
		testing.expect_value(t, prove(s, {x_is_y}, x_is_z), Answer.Refuted) // `y_is_z` was only for the first query
		testing.expect_value(t, prove(s, {}, x_is_y), Answer.Refuted)
		sum := make_add(s, make_subtract(s, x, y), make_add(s, y, make_integer(s, 1)))
		testing.expect_value(t, prove(s, {}, make_less(s, x, sum)), Answer.Proved)
		testing.expect_value(t, prove(s, {}, TRUE), Answer.Proved)
		testing.expect_value(t, prove(s, {}, FALSE), Answer.Refuted)
		testing.expect_value(t, prove(s, {FALSE}, x_is_y), Answer.Proved)

		// `x == nil or x == y`
		a := make_symbol(s, .Bool)
		x_is_null := make_equal(s, x, null)
		either := make_or(s, x_is_null, x_is_y)
		testing.expect_value(t, prove(s, {either, make_not(s, x_is_null)}, x_is_y), Answer.Proved)
		testing.expect_value(t, prove(s, {either}, x_is_y), Answer.Refuted)
		testing.expect_value(t, prove(s, {x_is_y, x_is_null, make_not(s, make_equal(s, y, null))}, FALSE), Answer.Proved)
		testing.expect_value(t, prove(s, {make_equal(s, a, x_is_y), a}, x_is_y), Answer.Proved)

		lowest, highest := make_integer(s, min(i128)), make_integer(s, max(i128))
		testing.expect_value(t, prove(s, {make_less(s, x, lowest)}, make_less(s, x, highest)), Answer.Proved)
		testing.expect_value(t, prove(s, {make_less(s, x, highest)}, make_less(s, x, lowest)), Answer.Refuted)
		testing.expect_value(t, prove(s, {make_less(s, x, y), make_less(s, y, z)}, make_less(s, x, z)), Answer.Proved)
	}
	testing.expect(t, !s.failed)
}

@(test)
test_solver_limit :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	s, ok := start_solver(rlimit = 100_000)
	if !testing.expect(t, ok) {
		return
	}
	defer stop_solver(s)

	// Nine different integers don't fit between 0 and 9, but it's hard to find out.
	assumptions: [dynamic]Term
	xs: [9]Term
	for &x, i in xs {
		x = make_symbol(s, .Int)
		append(&assumptions, make_less(s, make_integer(s, 0), x), make_less(s, x, make_integer(s, 9)))
		for y in xs[:i] {
			append(&assumptions, make_not(s, make_equal(s, x, y)))
		}
	}
	testing.expect_value(t, prove(s, assumptions[:], FALSE), Answer.Unknown)
	testing.expect(t, !s.failed)

	// Each query has its own limit.
	x_is_y, y_is_z := make_equal(s, xs[0], xs[1]), make_equal(s, xs[1], xs[2])
	testing.expect_value(t, prove(s, {x_is_y, y_is_z}, make_equal(s, xs[0], xs[2])), Answer.Proved)
}

@(test)
test_solver_failure :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	s, ok := start_solver()
	if !testing.expect(t, ok) {
		return
	}
	defer stop_solver(s)

	x, y := make_symbol(s, .Bool), make_symbol(s, .Bool)
	testing.expect_value(t, prove(s, {x}, y), Answer.Refuted)
	testing.expect(t, os.process_kill(s.process) == nil)
	testing.expect_value(t, prove(s, {y}, x), Answer.Unknown)
	testing.expect(t, s.failed)
	testing.expect_value(t, prove(s, {y}, x), Answer.Unknown)
}
