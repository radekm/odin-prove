package exits

import "base:runtime"

Allocator :: runtime.Allocator
Allocator_Error :: runtime.Allocator_Error

Node :: struct {
	next:  ^Node,
	value: int,
}

Error :: enum {
	None,
	Missing,
}

make_node :: proc(value: int, a: Allocator) -> (n: ^Node, err: Allocator_Error) {
	n = new(Node, a) or_return
	n.value = value
	return
}

make_two :: proc(a: Allocator) -> (result: ^Node, err: Allocator_Error) {
	first := make_node(1, a) or_return
	defer if err != nil {
		free(first, a)
	}
	first.next = make_node(2, a) or_return
	return first, nil
}

find :: proc(first: ^Node, value: int) -> (n: ^Node, ok: bool) {
	n = first
	for n != nil && n.value != value {
		n = n.next
	}
	return n, n != nil
}

// Without a name there is only one result.
unnamed :: proc(first: ^Node) -> bool {
	n := find(first, 1) or_return
	n.value = 2
	(n.next != nil) or_return
	n.next.value = 3
	check(n.next) or_return
	return true
}

check :: proc(n: ^Node) -> bool {
	return n.value == 0
}

pointer :: proc(first: ^Node) -> ^Node {
	missing(first) or_return // any other value than `nil` leaves the procedure
	return nil
}

missing :: proc(first: ^Node) -> ^Node {
	return first
}

pair :: proc(first: ^Node) -> (x, y: ^Node, err: Error) {
	return first, first, .None if first != nil else .Missing
}

spread :: proc(first: ^Node) -> (value: int, err: Error) {
	value = 1
	x, y := pair(first) or_return
	z, w: ^Node
	z, w = pair(x) or_return
	v, _, u := pair(y) or_return, 1
	value = u + w.value if z != nil && v != nil && w != nil else 0
	return
}

in_loops :: proc(first: ^Node, xs: []int) -> (count: int, ok: bool) {
	for x in xs {
		n := find(first, x) or_continue
		n.value += 1
		check(n) or_break
		count += 1
	}
	outer: for x in xs {
		for y in xs {
			switch y {
			case 1:
				(x == 1) or_break // leaves only `switch`
			case 2:
				(x == 2) or_break outer
			case 3:
				(x == 3) or_continue outer
			}
			count += 1
		}
	}
	return count, true
}

// Memory which is hidden by the loop is owned again after it.
header :: proc(first, p: ^Node, a: Allocator) -> (ok: bool) {
	defer free(p, a)
	for i := 0; check(find(first, i) or_return); i += (find(first, i) or_return).value {
		find(first, i) or_return
	}
	for i in 0 ..< (find(first, 1) or_return).value {
		(i < 5) or_return
	}
	return true
}
