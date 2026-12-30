package several_values

two_values :: proc(n: ^int) -> (int, ^int) {
	return 1, n
}

optional :: proc(n: ^int) -> (res: ^int, ok: bool) #optional_ok {
	return n, true
}

with_default :: proc(x: int, n: ^int = nil) {
}

without_default :: proc(x: int, n: ^int) {
}

one_pointer :: proc(n: ^int, ok := false) {
}

// The second value is used instead of the default one.
several :: proc(n: ^int) {
	with_default(two_values(n)) // ERROR: argument with several values isn't supported yet
	without_default(two_values(n)) // ERROR: argument `n` isn't supported yet
}

three_values :: proc(n: ^int) -> (int, ^int, bool) {
	return 1, n, true
}

after_or_return :: proc(n: ^int) -> bool {
	with_default(three_values(n) or_return) // ERROR: argument with several values isn't supported yet
	return true
}

only_first :: proc(n: ^int) {
	one_pointer(optional(n))
}
