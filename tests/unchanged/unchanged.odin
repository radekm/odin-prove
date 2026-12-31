package unchanged

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	prev, next: ^Node,
	value:      int,
}

List :: struct {
	first, last: ^Node,
}

push :: proc(list: ^List, n: ^Node) {
	n.prev, n.next = list.last, nil
	if list.last != nil {
		list.last.next = n
	} else {
		list.first = n
	}
	list.last = n
}

pop :: proc(list: ^List) -> ^Node {
	n := list.first
	if n != nil {
		list.first = n.next
		if list.first != nil {
			list.first.prev = nil
		} else {
			list.last = nil
		}
	}
	return n
}

// `b.prev` must be known after the last call, otherwise `a` would be lost.
three_variables :: proc() -> int {
	list: List
	a, b, c: Node
	push(&list, &a)
	push(&list, &b)
	push(&list, &c)
	return c.prev.prev.value
}

free_all_nodes :: proc(a: Allocator) {
	list: List
	n, m, o := new(Node, a), new(Node, a), new(Node, a)
	if n == nil || m == nil || o == nil {
		return
	}
	push(&list, n)
	push(&list, m)
	push(&list, o)
	free(pop(&list), a)
	free(pop(&list), a)
	free(pop(&list), a)
}

Position :: struct {
	line:  int,
	known: bool,
}

Text :: struct {
	name:     string,
	bytes:    []u8,
	lines:    [dynamic]int,
	position: Position,
	is_open:  bool,
	next:     ^Text,
}

// Strings, slices and dynamic arrays are the same ones as before, not only equal.
open :: proc(t: ^Text) {
	t.is_open = true
}

look :: proc(t: ^Text) -> bool {
	return t.is_open
}

use_text :: proc(t: ^Text, a: Allocator) {
	name, bytes, lines := t.name, t.bytes, t.lines
	open(t)
	look(t)
	if t.position.known {
		delete(name, a)
	}
	delete(t.bytes, a)
	delete(t.lines)
	_, _ = bytes, lines
}

// The field changes in between.
restore :: proc(t: ^Text, count: int) {
	next := t.next
	t.next = nil
	for _ in 0 ..< count {
		t.is_open = !t.is_open
	}
	t.next = next
}

keep_in_loop :: proc(t: ^Text, count: int) {
	for _ in 0 ..< count {
		t.is_open = !t.is_open
	}
}

// Another path leads to the same memory after the call.
move :: proc(from, to: ^List) {
	to.first, from.first = from.first, nil
}

use_moved :: proc(a: Allocator) {
	x, y: List
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	n.next = m
	x.first = n
	move(&x, &y)
	free(y.first.next, a)
	free(y.first, a)
}

// It can also be a name of a variable.
variable :: proc(unchanged: bool, p: ^Node, a: Allocator) {
	if !unchanged {
		free(p, a)
	}
}
