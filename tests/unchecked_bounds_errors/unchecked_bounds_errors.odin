package unchecked_bounds_errors

unknown_index :: proc(xs: []int, i: int) -> int #no_bounds_check {
	return xs[i] // ERROR: `xs[i]` isn't proved to be in bounds, and because of `#no_bounds_check` the program doesn't check it
}

without_lower_bound :: proc(xs: []int, i: int) -> int #no_bounds_check {
	return xs[i] if i < len(xs) else 0 // ERROR: `xs[i]` isn't proved to be in bounds
}

without_upper_bound :: proc(xs: []int, i: int) -> int #no_bounds_check {
	return xs[i] if i >= 0 else 0 // ERROR: `xs[i]` isn't proved to be in bounds
}

always_outside :: proc(xs: ^[2]int) -> int #no_bounds_check {
	return xs[2] // ERROR: `xs[2]` isn't proved to be in bounds
}

signed :: proc(table: ^[256]int, i: i8) -> int #no_bounds_check {
	return table[i] // ERROR: `table[i]` isn't proved to be in bounds
}

too_large :: proc(table: ^[255]int, i: u8) -> int #no_bounds_check {
	return table[i] // ERROR: `table[i]` isn't proved to be in bounds
}

// It's truncated to `int`.
huge :: proc(table: ^[4]int, i: u128) -> int #no_bounds_check {
	return table[i] if i < 4 else 0 // ERROR: `table[i]` isn't proved to be in bounds
}

variable :: proc(i: int) -> int #no_bounds_check {
	xs: [4]int
	return xs[i] // ERROR: `xs[i]` isn't proved to be in bounds
}

value :: proc(i: int) -> int #no_bounds_check {
	return make_numbers()[i] // ERROR: `make_numbers()[i]` isn't proved to be in bounds
}

make_numbers :: proc() -> [4]int {
	return {}
}

text :: proc(s: string, i: int) -> u8 #no_bounds_check {
	return s[i] // ERROR: `s[i]` isn't proved to be in bounds
}

address :: proc(xs: []int, i: int) -> ^int #no_bounds_check {
	return &xs[i] // ERROR: `xs[i]` isn't proved to be in bounds
}

longer :: proc(xs: []int, n: int) -> []int #no_bounds_check {
	return xs[:n] if n >= 0 else nil // ERROR: `xs[:n]` isn't proved to be in bounds
}

shorter :: proc(xs: []int, n: int) -> []int #no_bounds_check {
	return xs[n:] if n <= len(xs) else nil // ERROR: `xs[n:]` isn't proved to be in bounds
}

reversed :: proc(xs: []int, low, high: int) -> []int #no_bounds_check {
	if low < 0 || high < 0 || low > len(xs) || high > len(xs) {
		return nil
	}
	return xs[low:high] // ERROR: `xs[low:high]` isn't proved to be in bounds
}

iterated :: proc(xs: []int, n: int) #no_bounds_check {
	for x in xs[:n] { // ERROR: `xs[:n]` isn't proved to be in bounds
		_ = x
	}
}

block :: proc(xs: []int, i: int) {
	#no_bounds_check {
		xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	}
}

assignment :: proc(xs: []int, i: int) {
	#no_bounds_check xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
}

declaration :: proc(xs: []int, i: int) -> int {
	#no_bounds_check x := xs[i] // ERROR: `xs[i]` isn't proved to be in bounds
	return x
}

condition :: proc(xs: []int, i: int) {
	#no_bounds_check if xs[i] == 1 { // ERROR: `xs[i]` isn't proved to be in bounds
		return
	}
}

loop :: proc(xs: []int, i: int) {
	#no_bounds_check for n := 0; n < 3; xs[i] = n { // ERROR: `xs[i]` isn't proved to be in bounds
		n += 1
		#bounds_check {
			continue
		}
	}
}

after_fallthrough :: proc(xs: []int, i, kind: int) #no_bounds_check {
	switch kind {
	case 0:
		#bounds_check when size_of(int) > 0 {
			fallthrough
		}
	case:
		xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	}
}

after_checked_block :: proc(xs: []int, i, j: int) #no_bounds_check {
	#bounds_check {
		xs[i] = 1
	}
	xs[j] = 1 // ERROR: `xs[j]` isn't proved to be in bounds
}

nested :: proc() {
	inner :: proc(xs: []int, i: int) #no_bounds_check {
		xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	}
}

chosen :: proc(xs: []int, i: int) {
	#no_bounds_check when size_of(int) == 1 {
	} else when size_of(int) > 0 {
		xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	}
}

chosen_block :: proc(xs: []int, i: int) #no_bounds_check {
	#bounds_check when size_of(int) > 0 {
		#no_bounds_check {
			xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
		}
	}
}

// Deferred statements are checked according to the place where they are executed.
deferred_in_block :: proc(xs: []int, i: int) {
	#no_bounds_check {
		defer xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	}
}

deferred_at_end :: proc(xs: []int, i: int) #no_bounds_check {
	defer xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
}

unchecked_return :: proc(xs: []int, i: int) {
	defer xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	#no_bounds_check return
}

unchecked_break :: proc(xs: []int, i: int) {
	for {
		defer xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
		#no_bounds_check if len(xs) > 0 {
			break
		}
	}
}

unchecked_or_return :: proc(xs: []int, i: int, b: bool) -> bool {
	defer xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
	#no_bounds_check {
		same(b) or_return
	}
	return true
}

same :: proc(b: bool) -> bool {
	return b
}

promised :: proc(xs: []int, i, count: int) #no_bounds_check {
	check(i, count)
	xs[i] = 1 // ERROR: `xs[i]` isn't proved to be in bounds
}

// Nothing is promised by its contract.
check :: proc(i, count: int) {
	assert(0 <= i && i < count)
}

set_all :: proc(a: ^$A/[$N]$T, x: T) #no_bounds_check {
	for i in 0 ..< 4 {
		a[i] = x // ERROR: with A = [3]int, N = 3, T = int: `a[i]` isn't proved to be in bounds
	}
}

use :: proc() {
	numbers: [3]int
	set_all(&numbers, 1)
	flags: [5]bool
	set_all(&flags, true)
}

unrolled :: proc(xs: ^[4]int) #no_bounds_check {
	#unroll(2, tail=.None) for i in 0 ..< 4 { // UNPROVED: `tail` of `#unroll` with `#no_bounds_check` isn't supported yet
		xs[i] = 1
	}
}
