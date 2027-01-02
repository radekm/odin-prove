package library_generics

import sa "core:container/small_array"
import "core:slice"

LIMIT :: 4

Point :: struct {
	x, y: int,
}

// Names of its other types are also in `core:slice`.
Ordering :: struct {
	first: ^Ordering,
}

numbers :: proc(a := context.allocator) -> int {
	xs := make([]int, 5, a)
	slice.fill(xs, 3) // UNPROVED: the contract of `slice.fill` is trusted
	slice.sort(xs) // UNPROVED: the contract of `slice.sort` is trusted
	slice.swap(xs, 0, 1) // UNPROVED: the contract of `slice.swap` is trusted
	_, found := slice.binary_search(xs, 3) // UNPROVED: the contract of `slice.binary_search` is trusted
	both := slice.concatenate([][]int{xs, xs}, a) // UNPROVED: the contract of `slice.concatenate` is trusted
	delete(xs, a)
	defer delete(both, a)
	if found {
		return both[0]
	}
	biggest, _ := slice.max(both) // UNPROVED: the contract of `slice.max` is trusted
	return biggest
}

points :: proc(points: []Point, a := context.allocator) -> bool {
	copied, err := slice.clone(points, a) // UNPROVED: the contract of `slice.clone` is trusted
	if err != nil {
		return false
	}
	defer delete(copied, a)
	slice.reverse(copied) // UNPROVED: the contract of `slice.reverse` is trusted
	return slice.contains(copied, Point{1, 2}) // UNPROVED: the contract of `slice.contains` is trusted
}

// The result is a part of `names`, not of the copy.
smallest :: proc(names: []string, a := context.allocator) -> string {
	copied := slice.clone(names, a)
	slice.sort(copied)
	defer delete(copied, a)
	return copied[0] if len(copied) > 0 else ""
}

first_or_nothing :: proc(names: []string) -> string {
	return slice.first(names) if len(names) > 0 else "" // UNPROVED: the contract of `slice.first` is trusted
}

rest :: proc(names: []string) -> []string {
	_, others := slice.split_first(names) // UNPROVED: the contract of `slice.split_first` is trusted
	return others
}

use_freed :: proc(a := context.allocator) {
	xs := slice.clone([]int{1, 2}, a)
	p := slice.last_ptr(xs) // UNPROVED: the contract of `slice.last_ptr` is trusted
	delete(xs, a)
	if p != nil {
		p^ = 1 // ERROR: `p^` isn't proved to be in live memory
	}
	slice.sort(xs) // ERROR: `slice.sort` requires `owns data
}

fill_freed :: proc(name: string, a := context.allocator) -> bool {
	xs := make([]string, 2, a)
	slice.fill(xs, name)
	delete(name, a)
	return slice.contains(xs, "x") // ERROR: `slice.contains` needs live memory in `array`
}

// Instances in a generic procedure.
has :: proc(xs: []$T, x: T) -> bool {
	return slice.contains(xs, x)
}

use_has :: proc(names: []string) -> bool {
	return has(names, "a") && has([]int{1}, 1)
}

// `push` is a group and `append_elem` is another name of `push_back`.
small :: proc(name: string) -> string {
	names: sa.Small_Array(4, string)
	sa.push(&names, name) // UNPROVED: the contract of `container_small_array.push_back` is trusted
	sa.append_elem(&names, name)
	counts: sa.Small_Array(2, int)
	sa.push(&counts, 1, 2) // UNPROVED: the contract of `container_small_array.push_back_elems` is trusted
	if sa.len(counts) == 2 { // UNPROVED: the contract of `container_small_array.len` is trusted
		return sa.get(names, 0) // UNPROVED: the contract of `container_small_array.get` is trusted
	}
	return ""
}

small_freed :: proc(name: string, a := context.allocator) {
	names: sa.Small_Array(4, string)
	sa.push(&names, name)
	delete(name, a)
	_ = sa.get(names, 0) // ERROR: `container_small_array.get` needs live memory in `a.data`
}

// The type of the result is only in `core:slice`.
permutations :: proc(xs: []int, a := context.allocator) -> int {
	iter, err := slice.make_permutation_iterator(xs, a) // UNPROVED: the contract of `slice.make_permutation_iterator` is trusted
	if err != nil {
		return 0
	}
	defer delete(iter.counters, a)
	return len(iter.slice)
}

// The export writes both types as `Permutation_Iterator(string)`.
Permutation_Iterator :: struct($T: typeid) {
	first: ^T,
}

other_iterator :: proc(own: Permutation_Iterator(string), xs: []string, a := context.allocator) -> bool {
	iter, _ := slice.make_permutation_iterator(xs, a)
	_ = iter
	return own.first == nil // ERROR: field of type `Permutation_Iterator(string)`
}

ordering :: proc(o: ^Ordering) -> ^Ordering {
	return o.first
}

without_contract :: proc(xs: []int) -> bool {
	_ = slice.is_empty(xs) // UNPROVED: the contract of `slice.is_empty` is trusted
	return slice.size(xs) == 0 // ERROR: `trusted proc size:` is missing in `core/slice.proof`
}

// The contract of `cap` is wrong for numbers.
wrong_contract :: proc() {
	xs: sa.Small_Array(4, int)
	_ = sa.cap(xs)
}

// Constants of this package aren't visible in contracts of the library.
wrong_constant :: proc() {
	xs: sa.Small_Array(4, int)
	_ = sa.space(xs)
}

outside :: proc(name: string, i: int) -> string {
	names: sa.Small_Array(4, string)
	return sa.get(names, i) // ERROR: requires `0 <= index and index < N`, but `index < N` isn't proved
}
