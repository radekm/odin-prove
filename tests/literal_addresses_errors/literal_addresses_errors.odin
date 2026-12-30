package literal_addresses_errors

import "base:runtime"

Allocator :: runtime.Allocator

Empty :: struct {}

Node :: struct {
	value: int,
	next:  ^Node,
	empty: Empty,
}

global: ^Node

sum :: proc(n: ^Node) -> int {
	return n.value + (sum(n.next) if n.next != nil else 0)
}

take :: proc(n: ^Node) {
}

returned :: proc() -> (res: ^Node) {
	res = &Node{}
	return // ERROR: `returned` ensures `owns res`, but `owns res` isn't proved
}

after_block :: proc() -> int {
	n: ^Node
	{
		n = &Node{value = 1}
	}
	return n.value // ERROR: `n.value` isn't proved to be in live memory
}

after_if :: proc(is_first: bool) -> int {
	n: ^Node
	if is_first {
		n = &{value = 1}
	} else if n = (&{value = 2}); n.value == 1 {
	}
	return n.value // ERROR: `n.value` isn't proved to be in live memory
}

previous_iteration :: proc() {
	n: ^Node
	for _ in 0 ..< 3 {
		n = &Node{next = n}
	}
	if n != nil {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
}

kept :: proc() {
	n: ^Node
	for _ in 0 ..< 3 { // ERROR: invariant `n == nil or owns n` must hold after each iteration
		n = &Node{}
	}
}

taken :: proc() {
	take(&Node{}) // ERROR: `Node{...}` ends here, but `owns &Node{...}` isn't proved
}

taken_variable :: proc() {
	n := &Node{}
	take(n)
} // ERROR: `Node{...}` ends here, but `owns n` isn't proved

freed :: proc(a: Allocator) {
	n := &Node{}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, but only `owns n` is proved
}

in_arena :: proc(n: ^Node, a: Allocator) {
	n.next = &Node{} // ERROR: `n.next` is in memory from `a`
}

in_global :: proc() {
	global = &Node{} // ERROR: `global` is in a global variable
}

freed_field :: proc(m: ^Node, a: Allocator) {
	n := &Node{next = m}
	free(m, a)
	_ = sum(n) // ERROR: `sum` needs live memory in `n`
}

headers :: proc() {
	n: ^Node
	for n = (&Node{}); n != nil; n = nil { // ERROR: address of a literal in a header of a loop
	}
	e := &Empty{} // ERROR: address of a value with type `Empty` isn't supported yet: `&Empty{}`
	_ = e
}
