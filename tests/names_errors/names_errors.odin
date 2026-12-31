package names_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

List :: struct {
	first: ^Node,
	count: int,
}

look :: proc(n: ^Node) {
}

change :: proc(list: ^List) {
	list.first = nil
}

// The name is the local variable, not the parameter.
hidden_source :: proc(n: ^Node) {
	n := n
	for n != nil { // ERROR: the loop can change `n`
		n = n.next
	}
}

changed_source :: proc(first, second: ^Node) {
	n, m := first, first
	for n != nil { // ERROR: the loop can change `m`
		n, m = second, second
	}
}

changed_result :: proc(first: ^Node) -> (res: ^Node) {
	res = first
	n := first
	for n != nil { // ERROR: the loop can change `res`
		n = n.next
		res = n
	}
	return
}

changed_in_memory :: proc(first: ^Node, other: ^Node) {
	list := List{first = first}
	p := &list
	n := first
	for i in 0 ..< 3 { // ERROR: the loop can change `list`
		p.first = other
	}
	look(n)
}

changed_by_call :: proc(first: ^Node) {
	list := List{first = first}
	n := first
	for i in 0 ..< 3 { // ERROR: the loop can change `list`
		change(&list)
	}
	look(n)
}

owned_source :: proc(first: ^Node) {
	list := List{first = first}
	p := &list
	n := first
	for i in 0 ..< 3 { // ERROR: the loop can change `list`
		change(p)
	}
	look(n)
}

wrong_result :: proc(a, b: ^Node) -> (^Node, ^Node) {
	return b, a // ERROR: `wrong_result` ensures `return(0) via a and return(1) via b`, but `b via a` isn't proved
}

wrong_plain_return :: proc(a, b: ^Node) -> (^Node, ^Node) {
	return b, a // ERROR: `wrong_plain_return` ensures `return via a`, but `b via a` isn't proved
}

wrong_after_start :: proc(rest: ^string, other: string) {
	rest^ = other
	for i in 0 ..< 3 { // ERROR: invariant `owns rest and rest^ via old(rest^)` must hold before the loop
	}
}

wrong_param :: proc(n, other: ^Node) {
	n := other
	for i in 0 ..< 3 { // ERROR: invariant `n via param(n)` must hold before the loop, but `n via param(n)` isn't proved
	}
}

skip :: proc(rest: ^string, names: []string) {
}

// `rest` could point to memory of the literal after the call.
kept_literal :: proc(s: string) {
	rest := s
	skip(&rest, {"a", s}) // UNPROVED: borrowing from slice literal `{"a", s}`
}
