package conditional_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

Box :: struct {
	names: [2]string,
	nodes: [2]Node,
}

one_of_two :: proc(x, y: ^Node, is_first: bool, a: Allocator) {
	free(x if is_first else y, a)
	x.value = 1 // ERROR: `x.value` isn't proved to be in live memory
}

wrong_operand :: proc(x, y: ^Node, is_first: bool, a: Allocator) {
	free(y if is_first else x, a)
	if is_first {
		x.value = 1
	} else {
		y.value = 1
		x.value = 1 // ERROR: `x.value` isn't proved to be in live memory
	}
}

freed_operand :: proc(x: ^Node, is_freed: bool, a: Allocator) {
	_ = free_node(x, a) if is_freed else 0
	x.value = 1 // ERROR: `x.value` isn't proved to be in live memory
}

freed_in_condition :: proc(x: ^Node, a: Allocator) -> int {
	return x.value if free_node(x, a) == 1 else 0 // ERROR: `x.value` isn't proved to be in live memory
}

free_node :: proc(x: ^Node, a: Allocator) -> int {
	free(x, a)
	return 1
}

read_of_nil :: proc(x: ^Node) -> int {
	return x.value if x == nil else 0 // ERROR: `x.value` always accesses memory through `nil`
}

// The pointer isn't in the arena when it's from the other one.
other_arena :: proc(n, x, y: ^Node, is_first: bool, a, b: Allocator) {
	n.next = x if is_first else y // ERROR: `n.next` is in memory from `a`, so it can contain only pointers `in a`
}

local :: proc(n: ^Node, is_local: bool) -> ^Node {
	m: Node
	return &m if is_local else n // ERROR: `local` ensures `live return`
}

// Changes of the original would be visible in elements which are read later.
elements :: proc(x, y: [2]string, box: Box, is_first: bool) {
	_ = (x if is_first else y)[0] // ERROR: elements of a conditional expression aren't supported yet: `(x if is_first else y)`
	_ = (box if is_first else {}).names[1] // ERROR: elements of a conditional expression aren't supported yet
	_ = (box if is_first else {}).nodes[1].value // ERROR: elements of a conditional expression aren't supported yet
	for name in x if is_first else y { // ERROR: elements of a conditional expression aren't supported yet
		_ = name
	}
	for name in (box if is_first else {}).names { // ERROR: elements of a conditional expression aren't supported yet
		_ = name
	}
}
