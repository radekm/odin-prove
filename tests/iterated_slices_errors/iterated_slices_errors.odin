package iterated_slices_errors

import "base:runtime"

Allocator :: runtime.Allocator

Bag :: struct {
	names: []string,
	other: []string,
}

look :: proc() {
}

reload :: proc(bag: ^Bag) {
	bag.names = nil
}

bad_assigned :: proc(bag: ^Bag) {
	for _, i in bag.names { // ERROR: `bag.names` may be changed in the loop
		if i == 0 {
			bag.names = bag.other
		}
	}
}

bad_shorter :: proc(bag: ^Bag) {
	for &name in bag.names { // ERROR: `bag.names` may be changed in the loop
		if len(bag.names) > 1 {
			bag.names = bag.names[:1]
			name = ""
		}
	}
}

bad_call :: proc(bag: ^Bag) {
	for _ in bag.names { // ERROR: `bag.names` may be changed in the loop
		reload(bag)
	}
}

bad_continue :: proc(bag: ^Bag) {
	for _ in bag.names { // ERROR: `bag.names` may be changed in the loop
		look()
		bag.names = bag.other
		continue
	}
}

// Nothing says that other iterations kept it.
bad_without_invariant :: proc(bag: ^Bag) {
	for _ in bag.names { // ERROR: `bag.names` isn't proved to be in live memory
		look()
	}
}

// Contents of arenas aren't tracked.
bad_in_arena :: proc(bag: ^Bag, a: Allocator) {
	for _ in bag.names { // ERROR: `bag.names` may be changed in the loop
		look()
	}
}

bad_freed_in_second_loop :: proc(bag: ^Bag, a: Allocator) {
	for name in bag.names {
		delete(name, a)
	}
	for name in bag.names {
		delete(name, a) // ERROR: isn't proved
	}
}
