package generic_structures_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

push :: proc(first: ^Node($T), value: T, a: Allocator) -> ^Node(T) {
	n := new(Node(T), a)
	if n != nil {
		n.value, n.next = value, first
	}
	return n // ERROR: with T = string:
}

// It's wrong for all types, so it's reported once.
destroy :: proc(first: ^Node($T), a: Allocator) {
	n := first
	for n != nil {
		free(n, a)
		n = n.next // ERROR: with T = int: `n.next` isn't proved to be in live memory
	}
}

use_both :: proc(numbers: ^Node(int), names: ^Node(string), name: string, a: Allocator) {
	first := push(numbers, 1, a)
	if first == nil {
		return
	}
	destroy(first, a)
	first.value = 1 // ERROR: `first.value` isn't proved to be in live memory
	other := push(names, name, a)
	destroy(other, a)
}

// The value isn't in the same memory.
keep :: proc(n: ^Node($T), value: T) {
	n.value = value
}

use_keep :: proc(name: string) -> bool {
	number: Node(int)
	keep(&number, 1)
	text: Node(string)
	keep(&text, name)
	return number.value == 1 && text.value == "x" // ERROR: `text.value` isn't proved to be in live memory
}

// For strings `values` doesn't say that they are live.
first_is :: proc(n: ^Node($T), value: T, a: Allocator) -> bool {
	return n != nil && n.value == value // ERROR: with T = string: `n.value` isn't proved to be in live memory
}

use_first_is :: proc(numbers: ^Node(int), names: ^Node(string), a: Allocator) -> bool {
	return first_is(numbers, 1, a) && first_is(names, "x", a)
}

lose_value :: proc(n: ^Node([]$E), a: Allocator) {
	free(n, a)
	n.value = nil // ERROR: with E = int: `n.value` isn't proved to be in live memory
}

use_lose_value :: proc(a: Allocator) {
	if n := new(Node([]int), a); n != nil {
		lose_value(n, a)
	}
}

// The distinct version has the same `T`, but another `N`.
Distinct_Node :: distinct Node(int)

release :: proc(n: ^$N/Node($T), a: Allocator) {
	free(n, a)
	when N == Distinct_Node {
		free(n, a) // ERROR: with N = Distinct_Node, T = int:
	}
}

use_release :: proc(a: Allocator) {
	if n := new(Node(int), a); n != nil {
		release(n, a)
	}
	if n := new(Distinct_Node, a); n != nil {
		release(n, a)
	}
}

// Here only the parameter shows it.
Empty_Node :: distinct Node(int)

release_twice :: proc(n: ^Node($T), a: Allocator) {
	free(n, a)
	when type_of(n) == ^Empty_Node {
		free(n, a) // ERROR: with T = int:
	}
}

use_release_twice :: proc(a: Allocator) {
	if n := new(Node(int), a); n != nil {
		release_twice(n, a)
	}
	if n := new(Empty_Node, a); n != nil {
		release_twice(n, a)
	}
}
