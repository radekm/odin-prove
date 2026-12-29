package defers

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

at_end :: proc(a: Allocator) -> int {
	p := new(Node, a)
	defer free(p, a)
	p.value = 1
	return p.value
}

on_every_path :: proc(p: ^Node, a: Allocator) -> int {
	defer free(p, a)
	if p.next == nil {
		return 0
	}
	return p.value
}

freed_twice :: proc(p: ^Node, a: Allocator) {
	defer free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	free(p, a)
}

only_after_defer :: proc(p: ^Node, x: int, a: Allocator) {
	if x == 0 {
		free(p, a)
		return
	}
	defer free(p, a)
}

not_reached :: proc(p: ^Node, x: int, a: Allocator) -> ^Node {
	if x == 0 {
		return p
	}
	defer free(p, a)
	return nil
}

returned_and_freed :: proc(p: ^Node, a: Allocator) -> ^Node {
	defer free(p, a)
	return p // ERROR: `returned_and_freed` ensures `owns return from a`, but `owns p from a` isn't proved
}

reverse_order :: proc(p: ^Node, a: Allocator) {
	defer free(p, a)
	defer p.value = 1
}

wrong_order :: proc(p: ^Node, a: Allocator) {
	defer p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
	defer free(p, a)
}

at_end_of_block :: proc(p: ^Node, x: int, a: Allocator) {
	if x == 0 {
		defer free(p, a)
		p.value = 1
	}
	p.value = 2 // ERROR: `p.value` isn't proved to be in live memory
}

do_is_a_block :: proc(p: ^Node, x: int, a: Allocator) {
	if x == 0 do defer free(p, a)
	p.value = 2 // ERROR: `p.value` isn't proved to be in live memory
}

// Variables are read when the block ends.
last_value :: proc(p, q: ^Node, a: Allocator) {
	n := p
	defer {
		free(n, a)
		if n == p {
			free(q, a)
		} else {
			free(p, a)
		}
	}
	n = q
}

nested :: proc(p, q: ^Node, a: Allocator) {
	defer {
		defer free(p, a)
		p.next = q
		defer free(p.next, a)
	}
	p.value = 1
}

destroy :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; {
		next := n.next
		defer n = next
		defer free(n, a)
		if n.value == 0 {
			continue
		}
		n.value = 0
	}
}

freed_before_post :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next { // ERROR: `n.next` isn't proved to be in live memory
		defer free(n, a)
	}
}

deferred_loop :: proc(first: ^Node, a: Allocator) {
	n := first
	defer for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
	if n != nil {
		n.value = 1
	}
}

breaks :: proc(p: ^Node, x: int, a: Allocator) {
	for {
		defer p.value = 1
		if x == 0 {
			break
		}
		defer p.value = 2
		if x == 1 {
			continue
		}
		return
	}
	free(p, a)
}

written_after_free :: proc(p: ^Node, a: Allocator) {
	for {
		defer p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
		defer free(p, a)
		return
	}
}

before_fallthrough :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0:
		defer free(p, a)
		p.value = 1
		fallthrough
	case 1:
		p.value = 2 // ERROR: `p.value` isn't proved to be in live memory
	}
}

// Deferred statements see the returned value, but they can't change it.
sees_result :: proc(p: ^Node, x: int, a: Allocator) -> (result: ^Node) {
	result = nil
	defer if result == nil {
		free(p, a)
	}
	if x == 0 {
		return p
	}
	return nil
}

wrong_result :: proc(p: ^Node, x: int, a: Allocator) -> (result: ^Node) {
	defer if result != nil {
		free(result, a)
	}
	return p // ERROR: `wrong_result` ensures `return == nil or owns return from a`, but
}

resets :: proc(a: Allocator) -> int {
	defer free_all(a)
	n := new(Node, a)
	return n.value
}

returned_after_reset :: proc(a: Allocator) -> ^Node {
	defer free_all(a)
	return new(Node, a) // ERROR: `returned_after_reset` ensures `return in a`
}
