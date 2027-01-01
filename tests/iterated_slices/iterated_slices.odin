package iterated_slices

import "base:runtime"

Allocator :: runtime.Allocator

Bag :: struct {
	count: int,
	names: []string,
	other: []string,
}

look :: proc(name: string) -> int {
	return len(name)
}

// The memory is live, so nobody can store another slice there.
live :: proc(bag: ^Bag) -> int {
	total := 0
	for name in bag.names {
		total += look(name)
	}
	return total
}

owned :: proc(bag: ^Bag, a: Allocator) {
	for name in bag.names {
		delete(name, a)
		bag.count -= 1
	}
	delete(bag.names, a)
	bag.names = nil
}

// The address of `bag.names` is evaluated only once.
next_bag :: proc(bag, next: ^Bag) {
	bag := bag
	for name in bag.names {
		look(name)
		bag = next
	}
}

changed_back :: proc(bag: ^Bag) {
	for &name in bag.names {
		names := bag.names
		bag.names = nil
		name = ""
		bag.names = names
	}
}

changed_at_end :: proc(bag: ^Bag) {
	for _, i in bag.names {
		look("")
		if i == 1 {
			bag.names = nil
			break
		}
	}
}

variable :: proc(a: Allocator) {
	names := make([]string, 3, a)
	p := &names
	for &name in names {
		name = "x"
		look("")
	}
	delete(p^, a)
}
