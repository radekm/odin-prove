package slice_pointers_errors

import "base:runtime"

Allocator :: runtime.Allocator

sum :: proc(xs: []int) -> int {
	total := 0
	for x in xs {
		total += x
	}
	return total
}

freed_pointer :: proc(s: ^string, a: Allocator) -> int {
	free(s, a)
	return len(s) // ERROR: `s` isn't proved to be in live memory
}

part_of_freed_pointer :: proc(s: ^string, a: Allocator) -> string {
	free(s, a)
	return s[1:] // ERROR: `s` isn't proved to be in live memory
}

freed_elements :: proc(xs: ^[]int, a: Allocator) -> int {
	delete(xs^, a)
	n := len(xs)
	return n + xs[0] // ERROR: `xs[0]` isn't proved to be in live memory
}

part_after_delete :: proc(xs: ^[]int, a: Allocator) {
	part := xs[1:]
	delete(xs^, a)
	part[0] = 1 // ERROR: `part[0]` isn't proved to be in live memory
}

element_after_delete :: proc(xs: ^[]int, a: Allocator) {
	x := &xs[0]
	delete(xs^, a)
	x^ = 1 // ERROR: `x^` isn't proved to be in live memory
}

delete_part :: proc(xs: ^[]int, a: Allocator) {
	delete(xs[:], a)
	delete(xs[1:], a) // ERROR: needs `owns xs[1:] from a`
}

store_in_live :: proc(names: ^[]string, name: string) {
	names[0] = name // ERROR: `names[0]` is in memory which the caller only keeps live
}

store_part_in_live :: proc(s: ^string) {
	s^ = s[1:] // ERROR: `s^` is in memory which the caller only keeps live
}

always_nil :: proc() -> int {
	s: ^string
	return len(s) // ERROR: `s` always accesses memory through `nil`
}

part_of_nil :: proc() -> string {
	s: ^string
	return s[:] // ERROR: `s` always accesses memory through `nil`
}

always_outside :: proc(a: Allocator) {
	xs := make([]int, 2, a)
	p := &xs
	if len(xs) == 2 {
		p[2] = 1 // ERROR: `p[2]` is always out of bounds
	}
}

variable_ended :: proc() -> int {
	p: ^[]int
	{
		xs: []int
		p = &xs
	}
	return len(p) // ERROR: `p` isn't proved to be in live memory
}

// The compiler reads the slice again after it evaluates its indices.
replace :: proc(xs: ^[]int, other: []int) -> int {
	xs^ = other
	return 0
}

part_replaced_by_index :: proc(xs, other: []int, a: Allocator) -> int {
	xs := xs
	p := &xs
	part := p[replace(p, other):] // ERROR: `p` may be changed by the call in its index
	delete(other, a)
	return part[0]
}

element_replaced_by_index :: proc(xs, other: []int) {
	xs := xs
	p := &xs
	p[replace(p, other)] = 1 // ERROR: `p` may be changed by the call in its index
}

global_sizes: []int
global_pointer := &global_sizes

// The pointer never changes, but the slice does.
global_replaced_by_index :: proc() -> int {
	return global_pointer[clear_global()] // ERROR: `global_pointer` may be changed by the call in its index
}

clear_global :: proc() -> int {
	global_sizes = nil
	return 0
}

// The address of `p[0]` is evaluated only once.
changed_in_loop :: proc(rows, other: [][]int) -> int {
	rows := rows
	p := &rows
	total := 0
	for x in p[0] {
		total += x
		p^ = other
	}
	return total
}

iterate :: proc(xs: ^[]int) {
	for _ in xs { // ERROR: only `for` through numbers, slices, arrays and iterators is supported yet
	}
}

