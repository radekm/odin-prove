package exits_errors

import "base:runtime"

Allocator :: runtime.Allocator
Allocator_Error :: runtime.Allocator_Error

Node :: struct {
	next:  ^Node,
	value: int,
}

find :: proc(first: ^Node, value: int) -> (n: ^Node, ok: bool) {
	return first, first != nil && first.value == value
}

make_node :: proc(a: Allocator) -> (n: ^Node, err: Allocator_Error) {
	return new(Node, a)
}

// Other named results are returned as they are.
lost :: proc(p: ^Node, a: Allocator) -> (rest: ^Node, err: Allocator_Error) {
	free(p, a)
	n := make_node(a) or_return // ERROR: `lost` ensures `owns p from a`
	return n, nil // ERROR: `lost` ensures `owns p from a`
}

result_in_memory :: proc(a: Allocator) -> (first: ^Node, err: Allocator_Error) {
	p := &first
	p^ = make_node(a) or_return
	free(first, a)
	second := make_node(a) or_return // ERROR: `result_in_memory` ensures `first == nil or owns first from a`
	return second, nil
}

deferred :: proc(p: ^Node, a: Allocator) -> (ok: bool) {
	defer if !ok {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
	find(p, 1) or_return // here it's freed only once
	free(p, a)
	return check() // the deferred statement frees it again
}

check :: proc() -> bool {
	return false
}

deferred_error :: proc(p: ^Node, a: Allocator) -> (err: Allocator_Error) {
	defer if err == nil {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
	n := make_node(a) or_return
	free(n, a)
	p.value = 1
	free(p, a)
	return nil // the deferred statement frees it again
}

// Deferred statements see the returned value.
stored :: proc(p: ^Node, a: Allocator) -> (ok: bool) {
	ok = true
	defer if !ok {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
	}
	free(p, a)
	check() or_return
	return true
}

local :: proc(first: ^Node) -> (n: ^Node, ok: bool) {
	m: Node
	n = &m
	find(first, 1) or_return // ERROR: `local` ensures `live n`
	return nil, true
}

returned_pointer :: proc() -> ^Node {
	m: Node
	address(&m) or_return // ERROR: `returned_pointer` ensures `live return`
	return nil
}

address :: proc(m: ^Node) -> ^Node {
	return m
}

after_break :: proc(p: ^Node, xs: []int, a: Allocator) {
	for x in xs {
		(x == 1) or_break
		free(p, a)
		p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
		return
	}
	free(p, a)
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

// The next iteration would free it again.
after_continue :: proc(p: ^Node, xs: []int, a: Allocator) {
	for x in xs { // ERROR: invariant `owns p from a` must hold after each iteration
		free(p, a)
		(x == 1) or_continue
		return
	}
}

// It leaves the loop, not only `switch`.
outer_loop :: proc(p: ^Node, xs: []int, a: Allocator) {
	outer: for x in xs {
		switch x {
		case 1:
			free(p, a)
			check() or_break outer
		}
		return
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
}

in_header :: proc(p: ^Node, a: Allocator) -> (ok: bool) {
	for i := 0; i < 3; i += (find(p, i) or_return).value { // ERROR: `in_header` ensures `p == nil`
		p.value = 1
	}
	return true // ERROR: `in_header` ensures `p == nil`
}

unsupported :: proc(xs: []int) -> (names: []string, all: []int) {
	x := values(xs) or_return // ERROR: deciding by a value of type `[]int` isn't supported yet: `values(xs) or_return`
	for x in xs {
		for i := 0; (find(nil, i) or_break).value > 0; i += 1 { // ERROR: in a header of a loop or in `case` isn't supported yet
		}
		for i := 0; i < 3; i += (find(nil, i) or_break).value { // ERROR: in a header of a loop or in `case` isn't supported yet
		}
		for i in 0 ..< (find(nil, x) or_continue).value { // ERROR: in a header of a loop or in `case` isn't supported yet
		}
		switch x {
		case (find(nil, 1) or_break).value: // ERROR: in a header of a loop or in `case` isn't supported yet
		}
		find(nil, x) or_continue
	}
	return nil, x
}

values :: proc(xs: []int) -> ([]int, []int) {
	return xs, xs
}
