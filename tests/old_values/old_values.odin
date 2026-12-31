package old_values

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	prev, next: ^Node,
	value:      int,
}

List :: struct {
	first, last: ^Node,
	is_shared:   bool,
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

three_variables :: proc() -> int {
	list: List
	a, b, c: Node
	push(&list, &a)
	push(&list, &b)
	push(&list, &c)
	return a.value + b.value + c.value
}

// The allocator is known even though `ensures` say which node is returned only after `owns`.
free_both :: proc(a: Allocator) {
	list: List
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	push(&list, n)
	push(&list, m)
	free(m.prev, a)
	free(m, a)
}

push_front :: proc(list: ^List, n: ^Node) {
	n.next = list.first
	list.first = n
}

fill :: proc(count: int, a: Allocator) {
	list: List
	for _ in 0 ..< count {
		if n := new(Node, a); n != nil {
			push_front(&list, n)
		}
	}
	for n := list.first; n != nil; {
		next := n.next
		free(n, a)
		n = next
	}
}

// Nothing else can name the nodes after the call.
clear_list :: proc(list: ^List) {
	list.first, list.last = nil, nil
}

use_cleared :: proc(a: Allocator) {
	list: List
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return
	}
	list = {first = n, last = m}
	clear_list(&list)
	free(n, a)
	free(m, a)
}

take_all :: proc(list: ^List, a: Allocator) -> ^Node {
	first := list.first
	list.first = nil
	return first
}

use_taken :: proc(list: ^List, a: Allocator) {
	first := list.first
	_ = take_all(list, a)
	destroy(first, a)
}

destroy :: proc(n: ^Node, a: Allocator) {
	n := n
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

// The boolean changes, so contracts need its value from the beginning.
release :: proc(list: ^List, n: ^Node, a: Allocator) {
	if !list.is_shared {
		free(n, a)
	}
	list.is_shared = !list.is_shared
}

use_release :: proc(n: ^Node, a: Allocator) {
	list := List{is_shared = true}
	release(&list, n, a)
	n.value += 1
	release(&list, n, a)
}

// `old` in invariants is from the beginning of the procedure too, not from the beginning of the loop.
swap_often :: proc(list: ^List, count: int) {
	list.first, list.last = list.last, list.first
	for _ in 0 ..< count {
		list.is_shared = !list.is_shared
	}
	list.first, list.last = list.last, list.first
}

replace_first :: proc(list: ^List, n: ^Node) -> (list_first: ^Node) {
	list := list
	list_first = list.first
	list.first = n
	list = nil
	return
}

use_replaced :: proc(n, m: ^Node, a: Allocator) {
	list := List{first = n}
	taken := replace_first(&list, m)
	taken.value = 1
	free(taken, a)
	free(list.first, a)
}

Text :: struct {
	name:  string,
	bytes: []u8,
	lines: [dynamic]int,
}

take_name :: proc(t: ^Text) {
	t.name, t.bytes = "", nil
	clear(&t.lines)
}

use_names :: proc(t: ^Text, a: Allocator) {
	name, bytes, lines := t.name, t.bytes, t.lines
	take_name(t)
	delete(name, a)
	delete(bytes, a)
	delete(lines)
}
