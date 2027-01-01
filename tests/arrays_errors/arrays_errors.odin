package arrays_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value:    int,
	next:     ^Node,
	children: [2]^Node,
}

Buffer :: struct {
	bytes: [64]u8,
	used:  int,
}

table: [2]^Node

look :: proc(names: [2]string) {
}

look_at_node :: proc(n: ^Node) {
}

take_node :: proc(n: ^Node) {
}

keep_in :: proc(xs: []u8, a: Allocator) {
}

part_of_local :: proc() -> []int {
	xs: [4]int
	part := xs[:]
	return part // ERROR: `part_of_local` ensures `live return`, but `live
}

part_after_scope :: proc() {
	part: []int
	{
		xs: [4]int
		part = xs[1:]
	}
	if len(part) > 0 {
		part[0] = 1 // ERROR: `part[0]` isn't proved to be in live memory
	}
}

reference_after_scope :: proc() {
	first: int
	p := &first
	{
		xs: [4]int
		for &x in xs {
			p = &x
		}
	}
	p^ = 1 // ERROR: `p^` isn't proved to be in live memory
}

part_after_free :: proc(buffer: ^Buffer, a: Allocator) {
	bytes := buffer.bytes[:]
	free(buffer, a)
	bytes[0] = 1 // ERROR: `bytes[0]` isn't proved to be in live memory
}

element_after_free :: proc(xs: ^[4]int, a: Allocator) {
	x := &xs[1]
	free(xs, a)
	x^ = 1 // ERROR: `x^` isn't proved to be in live memory
}

delete_part :: proc(buffer: ^Buffer, a: Allocator) {
	delete(buffer.bytes[:], a) // ERROR: needs `owns buffer.bytes[:] from a`, which isn't proved
}

free_element :: proc(xs: ^[4]int, a: Allocator) {
	free(&xs[0], a) // ERROR: `free(&xs[0], a)` needs `owns &xs[0] from a`, which isn't proved
}

free_array_in_structure :: proc(buffer: ^Buffer, a: Allocator) {
	free(&buffer.bytes, a) // ERROR: needs `owns &buffer.bytes from a`, but only `owns &buffer.bytes` is proved
}

own_element :: proc(nodes: ^[4]Node) {
	take_node(&nodes[0])
} // ERROR: `own_element` ensures `owns nodes`, but `owns nodes` isn't proved

pass_deleted :: proc(a: Allocator) {
	copy := strings.clone("x", a) // UNPROVED: the contract of `strings.clone` is trusted
	names := [2]string{copy, "x"}
	delete(copy, a)
	look(names) // ERROR: `look` needs live memory in `names` and everything reachable from it, but `copy` isn't proved
}

read_deleted :: proc(names: [2]string, a: Allocator) {
	names := names
	copy := strings.clone("x", a)
	names[0] = copy
	delete(copy, a)
	if len(names[1]) > 0 {
		_ = names[1][0] // ERROR: `names[1][0]` isn't proved to be in live memory
	}
}

read_freed_from_copy :: proc(a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	other: Node
	other.children[1] = n
	copy := other
	free(n, a)
	look_at_node(&copy) // ERROR: `look_at_node` needs live memory in `n` and everything reachable from it, but `n` isn't proved
}

// Elements aren't copied before the loop.
stored_in_loop :: proc(name: string, a: Allocator) {
	names := [2]string{name, name}
	for x in names {
		if len(x) > 0 {
			_ = x[0] // ERROR: `x[0]` isn't proved to be in live memory
		}
		copy := strings.clone("x", a)
		names[1] = copy
		delete(copy, a)
	}
}

freed_in_loop :: proc(n: ^Node, a: Allocator) {
	for child in n.children { // ERROR: elements of `n.children` aren't proved to be in live memory
		free(n, a)
	}
}

freed_reference :: proc(xs: []int, a: Allocator) {
	for &x in xs {
		delete(xs, a)
		x = 1 // ERROR: `x` isn't proved to be in live memory
		break
	}
}

unknown_children :: proc(n: ^Node) {
	if child := n.children[0]; child != nil {
		child.value = 1 // ERROR: `child.value` isn't proved to be in live memory
	}
}

// Only one of the elements is known to be freed.
free_one_element :: proc(a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	nodes := [2]^Node{n, nil}
	free(nodes[0], a) // ERROR: `free(nodes[0], a)` needs `owns ? from a`, which isn't proved
}

allocated_in_loop :: proc(a: Allocator) {
	nodes: [4]^Node
	for i in 0 ..< len(nodes) {
		nodes[i] = new(Node, a)
	}
	if n := nodes[0]; n != nil {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
}

store_to_live :: proc(n: ^Node) {
	n.children[0] = n // ERROR: `n.children[0]` is in memory which the caller only keeps live
}

store_to_live_reference :: proc(n: ^Node) {
	for &child in n.children {
		child = n // ERROR: `child` is in memory which the caller only keeps live
	}
}

store_to_global :: proc(n: ^Node) {
	table[1] = n // ERROR: `table[1]` is in a global variable
}

store_from_other_arena :: proc(n: ^Node, a, b: Allocator) {
	n.children[0] = new(Node, b) // ERROR: it can contain only pointers `in a`
}

move_local_part :: proc(a: Allocator) {
	bytes: [4]u8
	keep_in(bytes[:], a) // ERROR: `bytes[:] in a` needs the same for the whole array, but `&bytes in a` isn't proved
}

moved_with_part :: proc(a: Allocator) {
	buffer := new(Buffer, a)
	if buffer == nil {
		return
	}
	keep_in(buffer.bytes[:], a) // the whole structure was moved
	free(buffer, a) // ERROR: `free(buffer, a)` needs `owns buffer from a`, which isn't proved
}

always_outside :: proc(i: int) {
	xs: [4]int
	if i > 3 {
		xs[i] = 1 // ERROR: `xs[i]` is always out of bounds
	}
}

always_outside_part :: proc(xs: ^[4]int, i: int) {
	if i > 4 {
		_ = xs[:i] // ERROR: `xs[:i]` is always out of bounds
	}
}

limit_after_free :: proc(n: ^Node, a: Allocator) {
	for i in 0 ..< n.value { // ERROR: `n.value` isn't proved to be in live memory
		free(n, a)
	}
}

// The limit isn't evaluated after the last iteration, so `m` can be `nil` then.
limit_after_last :: proc(first: ^Node, n: ^Node, a: Allocator) {
	m := first
	for _ in 0 ..= m.value {
		m = m.next
	}
	if m == nil {
		free(n, a)
	}
	n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
}

change_iterated :: proc() {
	lists: [2][]int
	for x in lists[0] { // ERROR: `lists[0]` may be changed in the loop
		for &list in lists {
			list = nil
		}
	}
}

change_iterated_by_reference :: proc(lists: ^[4][]int) {
	for &list in lists {
		for x in list { // ERROR: `list` isn't proved to be in live memory
			list = nil
		}
	}
}

number_in_range :: proc(n: ^Node, m: ^Node, a: Allocator) {
	for i in 1 ..= 2 {
		if i == 2 {
			free(n, a)
		}
		if i == 1 {
			free(m, a)
		}
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
		m.value = 1 // ERROR: `m.value` isn't proved to be in live memory
		break
	}
}

number_out_of_range :: proc(n: ^Node, a: Allocator) {
	for i in 1 ..< 2 {
		if i < 1 || i > 1 {
			free(n, a)
		}
		n.value = 1
		if i == 1 {
			free(n, a)
		}
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
		break
	}
}

list_with_children :: proc(n: ^Node, a: Allocator) {
	look_at_node(n) // ERROR: predicate `list` doesn't say it about all pointers in its memory
}

changed_elements :: proc(name: string, count: int, a: Allocator) {
	names: [2]string
	names[1] = name
	first := &names[0]
	for _ in 0 ..< count {
		if len(first^) > 0 {
			_ = first^[0] // ERROR: `first^[0]` isn't proved to be in live memory
		}
		copy := strings.clone(name, a)
		first^ = copy
		delete(copy, a)
	}
}

changed_empty_elements :: proc(name: string, count: int, a: Allocator) {
	names: [2]string
	first := &names[0]
	for _ in 0 ..< count {
		if len(first^) > 0 {
			_ = first^[0] // ERROR: `first^[0]` isn't proved to be in live memory
		}
		copy := strings.clone(name, a)
		first^ = copy
		delete(copy, a)
	}
}

part_of_nil :: proc(xs: ^[4]int) -> bool {
	if xs == nil {
		part := xs[:] // ERROR: `xs` always accesses memory through `nil`
		return part == nil
	}
	return false
}

copied_element :: proc(name: string, a: Allocator) {
	nodes: [2]Node
	next := new(Node, a)
	nodes[1].next = next
	n := nodes[1]
	free(next, a)
	if n.next != nil {
		n.next.value = 1 // ERROR: `n.next.value` isn't proved to be in live memory
	}
}
