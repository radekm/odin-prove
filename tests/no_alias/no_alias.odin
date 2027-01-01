package no_alias

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

List :: struct {
	first: ^Node,
	count: int,
}

Item :: struct {
	data:     ^int,
	is_empty: bool,
}

set :: proc(#no_alias a: ^int, b: ^int) -> int {
	a^ = 1
	b^ = 2
	return a^
}

set_node :: proc(#no_alias n: ^Node, m: ^Node) {
	n.value = 1
	m.value = 2
}

push :: proc(#no_alias n: ^Node, list: ^List) {
	n.next = list.first
	list.first = n
	list.first.value = 1
}

add :: proc(#no_alias xs: []int, ys: []int) {
	for y, i in ys {
		if i < len(xs) {
			xs[i] += y
		}
	}
}

fill :: proc(#no_alias xs: ^[dynamic]int, ys: []int) {
	for y in ys {
		append(xs, y)
	}
}

length :: proc(#no_alias xs: ^[dynamic]int, ys: []int) -> int {
	return len(xs) + len(ys)
}

skip :: proc(#no_alias text: ^string, prefix: string) {
	if len(text) > len(prefix) {
		text^ = text[len(prefix):]
	}
}

both :: proc(#no_alias a, b: ^Node) {
	a.value = 1
	b.value = 2
}

either :: proc(#no_alias a: ^Node, #no_alias b: ^Node = nil) {
	if a != nil {
		a.value = 1
	}
	if b != nil {
		b.value = 2
	}
}

reset :: proc(#no_alias n: ^Node) {
	n.value = 0
}

reset_all :: proc(#no_alias nodes: []Node) {
	for &n in nodes {
		n.value = 0
	}
}

reset_named :: proc(names: []string, #no_alias n: ^Node) {
	n.value = len(names)
}

use_item :: proc(#no_alias item: ^Item) {
	if !item.is_empty {
		item.data^ = 1
	}
}

set_with_item :: proc(#no_alias p: ^int, item: ^Item) {
	p^ = 1
	use_item(item)
}

destroy :: proc(#no_alias first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

external :: proc(#no_alias a: ^int, b: ^int) {
}

variables :: proc() {
	x, y: int
	_ = set(&x, &y)
	external(&x, &y)
	n, m: Node
	_ = set(&n.value, &m.value)
	m.next = &n
	set_node(&n, nil)
	list: List
	_ = set(&list.count, &n.value)
	push(&n, &list)
	push(&m, &list)
}

parts :: proc(k: int) {
	xs: [4]int
	add(xs[:2], xs[2:])
	add(xs[2:], xs[:2])
	add(xs[:0], xs[:])
	add(nil, xs[:])
	add(xs[:], {1, 2})
	_ = set(&xs[0], &xs[1])
	if 0 < k && k < 4 {
		add(xs[:k], xs[k:])
		_ = set(&xs[0], &xs[k])
	}
}

headers :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	defer delete(xs)
	_ = length(&xs, xs[:])
	ys: [2]int
	fill(&xs, ys[:])
	text := "abc"
	skip(&text, text)
}

nodes_in_array :: proc() {
	nodes: [3]Node
	other: Node
	nodes[0].next = &other
	reset_all(nodes[:])
	reset_all(nil)
	nodes[0].next, nodes[1].next = nil, nil
	nodes[2].next = &nodes[1]
	both(&nodes[0], &nodes[1])
	reset(&nodes[1])
	reset_named({"a", "b"}, &nodes[0])
}

no_memory :: proc(n: ^Node) {
	either(nil)
	either(nil, n)
	either(n)
}

known_next :: proc(n: ^Node) {
	reset(n)
}

items :: proc(item: ^Item) {
	use_item(item)
}

with_item :: proc(item: ^Item) {
	x: int
	set_with_item(&x, item)
}

lists :: proc(first, second: ^Node, a: Allocator) {
	destroy(first, a)
	destroy(second, a)
}

in_loop :: proc(xs: []int) {
	x: int
	for i in 0 ..< len(xs) {
		x = set(&x, &xs[i])
	}
}
