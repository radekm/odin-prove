package slice_pointers_check_nil

unchecked :: proc(s: ^string) -> int {
	return len(s) // ERROR: `s` may access memory through `nil`
}

unchecked_part :: proc(xs: ^[]int) -> []int {
	return xs[1:] // ERROR: `xs` may access memory through `nil`
}

checked :: proc(xs: ^[]int) -> int {
	if xs == nil || len(xs) == 0 {
		return 0
	}
	return xs[0]
}
