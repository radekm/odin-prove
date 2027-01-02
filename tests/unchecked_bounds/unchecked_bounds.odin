package unchecked_bounds

sum :: proc(xs: []int) -> (total: int) #no_bounds_check {
	for i in 0 ..< len(xs) {
		total += xs[i]
	}
	return
}

last :: proc(xs: []int) -> int {
	if len(xs) == 0 {
		return 0
	}
	#no_bounds_check return xs[len(xs) - 1]
}

// The index can't be negative.
get_unsigned :: proc(xs: ^[4]int, i: uint) -> int #no_bounds_check {
	return xs[i] if i < 4 else 0
}

part_unsigned :: proc(xs: ^[4]int, i: uint) -> []int #no_bounds_check {
	return xs[:i] if i <= 4 else nil
}

// The index fits in the table.
translate :: proc(table: ^[256]u8, text: []u8) #no_bounds_check {
	for &c in text {
		c = table[c]
	}
}

// Only the statement with the directive isn't checked.
statements :: proc(xs: []int, i: int) {
	#no_bounds_check {
		if 0 <= i && i < len(xs) {
			xs[i] = 1
		}
	}
	xs[i + 1] = 2
	#no_bounds_check if len(xs) > 1 {
		xs[1] = 3
		#bounds_check {
			xs[i] = 4
		}
		#bounds_check xs[i] = 5
	}
	xs[i] = 6
}

parts :: proc(xs: []int, n: int) -> []int #no_bounds_check {
	if n < 0 || len(xs) < n {
		return nil
	}
	_ = xs[:n]
	return xs[n:]
}

// The checked access before says that the index is in bounds.
repeated :: proc(xs: []int, i: int) -> int {
	xs[i] = 1
	#no_bounds_check {
		return xs[i]
	}
}

// Deferred statements are checked according to the place where they are executed.
deferred :: proc(xs: []int, i: int) #no_bounds_check {
	defer xs[0] = 1
	#bounds_check {
		defer xs[i] = 1
	}
	#bounds_check if len(xs) < 2 {
		return
	}
}

deferred_checked :: proc(xs: []int, i: int) {
	#no_bounds_check defer xs[i] = 1
	for {
		defer xs[i] = 2
		#no_bounds_check {
			if len(xs) > 1 {
				xs[0] = 1
			}
		}
		if i == 0 {
			break
		}
	}
}

checked_return :: proc(xs: []int, i: int) {
	#no_bounds_check {
		defer xs[i] = 1
		#bounds_check return
	}
}

// The post statement belongs to the loop, not to `continue`.
post_statement :: proc(xs: []int, i: int) {
	for n := 0; n < 3; xs[i] = n {
		n += 1
		#no_bounds_check {
			continue
		}
	}
}

after_loop :: proc(xs: []int, i: int) {
	for {
		#no_bounds_check {
			break
		}
	}
	xs[i] = 1
}

after_switch :: proc(xs: []int, i, kind: int) {
	switch kind {
	case 0:
		#no_bounds_check if len(xs) > 0 {
			break
		}
	}
	xs[i] = 1
}

// A nested procedure has its own directive.
outer :: proc(xs: []int, i: int) #no_bounds_check {
	inner :: proc(xs: []int, i: int) {
		xs[i] = 1
	}
	inner(xs, i)
}

chosen :: proc(xs: []int, i: int) {
	#no_bounds_check when size_of(int) > 0 {
		#bounds_check {
			xs[i] = 1
		}
		defer xs[i] = 2
	}
	xs[i] = 3
}

// These calls always check their arguments.
calls :: proc(xs: ^[dynamic]int, i: int) #no_bounds_check {
	_ = pop(xs)
	ordered_remove(xs, i)
}


// Only `tail=.None` could skip iterations.
unrolled :: proc(xs: ^[4]int) #no_bounds_check {
	#unroll for i in 0 ..< 4 {
		xs[i] = 2
	}
	#unroll(2) for i in 0 ..< 4 {
		xs[i] = 1
	}
	#bounds_check {
		#unroll(2, tail=.None) for i in 0 ..< 4 {
			xs[i] = 1
		}
	}
}

// The directive stays in all instances.
set_all :: proc(a: ^$A/[$N]$T, x: T) #no_bounds_check {
	for i in 0 ..< N {
		a[i] = x
	}
}

use :: proc() {
	numbers: [3]int
	set_all(&numbers, 1)
	flags: [5]bool
	set_all(&flags, true)
}
