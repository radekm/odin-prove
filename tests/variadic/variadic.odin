package variadic

import "base:runtime"

Allocator :: runtime.Allocator

sum :: proc(xs: ..int, scale := 1) -> int {
	total := 0
	for x in xs {
		total += x
	}
	return total * scale
}

use_sum :: proc(xs: []int) -> int {
	pair := [2]int{1, 2}
	return sum() + sum(1) + sum(1, 2, scale = 3) + sum(..xs) + sum(..pair[:]) + sum(xs = xs) + sum(sum(1), sum(2, 3))
}

longest :: proc(first: string, others: ..string) -> string {
	res := first
	for other in others {
		if len(other) > len(res) {
			res = other
		}
	}
	return res
}

total_length :: proc(names: ..string) -> int {
	total := 0
	for name in names {
		total += len(name)
		if name == "x" {
			total += 1
		}
	}
	return total
}

use_names :: proc(name: string, names: []string) -> string {
	if total_length(name, "a", name[1:]) > 3 {
		return longest(name)
	}
	return longest(name, ..names)
}

// The slice with arguments is on the stack.
borrow :: proc(name: string) -> string {
	return longest(name, name) // UNPROVED: `borrow` isn't verified, borrowing from slice literal
}

keep :: proc(names: ..string) -> []string {
	return names
}

use_keep :: proc(name: string) {
	names := keep(name) // UNPROVED: `use_keep` isn't verified, borrowing from slice literal
	_ = names[0]
}

freed :: proc(name: string, a: Allocator) -> int {
	delete(name, a)
	return total_length("a", name) // ERROR: `total_length` needs live memory in `names`
}

free_all_names :: proc(a: Allocator, names: ..string) {
	for name in names {
		delete(name, a) // ERROR: `delete(name, a)`
	}
}

replace :: proc(xs: ..^int) {
	for &x in xs {
		x = nil // ERROR: is in memory which the caller only keeps live
	}
}

// Generic.
push :: proc(to: ^[dynamic]$T, values: ..T) {
	for value in values {
		append(to, value)
	}
}

use_generic :: proc(name: string, a: Allocator) {
	numbers := make([dynamic]int, a)
	push(&numbers, 1, 2, 3)
	push(&numbers)
	names := make([dynamic]string, a)
	push(&names, name)
}

anything :: proc(xs: ..any) { 
}

use_anything :: proc(x: ^int) {
	anything(x, 1) // UNPROVED: value of type `any` isn't supported yet
}
