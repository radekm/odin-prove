package compared_numbers_errors

import "base:runtime"

Allocator :: runtime.Allocator

Stack :: struct {
	data: [8]int,
	len:  int,
}

Node :: struct {
	value: int,
	name:  string,
}

less :: proc(x: int) -> int {
	return x // ERROR: `less` ensures `return < 5`, but `return < 5` isn't proved
}

less_equal :: proc(x: int) -> int {
	return x // ERROR: `return <= 4` isn't proved
}

greater :: proc(x: int) -> int {
	return x // ERROR: `return > 5` isn't proved
}

greater_equal :: proc(x: int) -> int {
	return x // ERROR: `return >= 6` isn't proved
}

equal :: proc(x: int) -> int {
	return x // ERROR: `return == 5` isn't proved
}

not_equal :: proc(x: int) -> int {
	return x // ERROR: `return != 5` isn't proved
}

// A negative number isn't the same one.
negative :: proc(x: int) -> int {
	return x // ERROR: `return <= -5` isn't proved
}

// Nothing is known when the condition doesn't hold.
implication :: proc(x: int) -> int {
	return x // ERROR: `x >= 0 ==> return > 0`, but `return > 0` isn't proved
}

push :: proc(s: ^Stack) {
	s.len += 1
} // ERROR: `push` ensures `owns s and s.len <= 8`, but `s.len <= 8` isn't proved

look :: proc(s: ^Stack) -> int {
	return s.len
}

// `look` doesn't say that it keeps the number.
use_look :: proc(s: ^Stack) {
	look(s)
} // ERROR: `s.len <= 8` isn't proved

// The predicate holds only for the previous value.
look_at_valid :: proc(s: ^Stack) {
	look(s)
} // ERROR: `valid(s)`

missing_requirement :: proc(x: int) {
	needs_positive(x) // ERROR: `needs_positive` requires `x > 0`, but `x > 0` isn't proved
}

needs_positive :: proc(x: int) {
}

lengths :: proc(xs: []int, text: string) {
	needs_same_length(xs, text) // ERROR: `needs_same_length` requires `len(xs) == len(text)`, but
}

needs_same_length :: proc(xs: []int, text: string) {
}

lost_in_loop :: proc(n: int) -> int {
	i := 0
	for i < n { // ERROR: invariant `i <= 10` must hold
		i += 1
	}
	return i
}

elements :: proc(nodes: []^Node, x: int) {
	nodes[0].value = x
} // ERROR: `n.value <= 5` isn't proved

other_field :: proc(nodes: []Node) {
} // ERROR: `len(x.name) <= 5` isn't proved

// Only unsigned numbers can't be negative.
signed :: proc(x: int) -> int {
	return x // ERROR: `return >= 0` isn't proved
}
