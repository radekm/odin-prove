package lent_elements

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

Table :: struct {
	buckets: [8]List,
	count:   int,
}

push :: proc(list: ^List, value: int, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.value, n.next = value, list.first
	list.first = n
	list.count += 1
}

destroy :: proc(list: ^List, a: Allocator) {
	for n := list.first; n != nil; {
		next := n.next
		free(n, a)
		n = next
	}
	list^ = {}
}

add :: proc(t: ^Table, value: int, a: Allocator) {
	i := uint(value) % len(t.buckets)
	push(&t.buckets[i], value, a)
	t.count += 1
}

destroy_table :: proc(t: ^Table, a: Allocator) {
	for &list in t.buckets {
		destroy(&list, a)
	}
	free(t, a)
}

on_stack :: proc(a: Allocator) -> int {
	lists: [2]List
	push(&lists[0], 1, a)
	push(&lists[1], 2, a)
	push(&lists[0], 3, a)
	first := &lists[0]
	push(first, 4, a)
	count := first.count + lists[1].count
	destroy(&lists[0], a)
	destroy(&lists[1], a)
	return count
}

in_slice :: proc(lists: []List, a: Allocator) {
	for i in 0 ..< len(lists) {
		push(&lists[i], i, a)
	}
	for &list, i in lists {
		push(&list, i, a)
	}
	if len(lists) > 2 {
		move(&lists[0], &lists[1])
		lists[2].count = lists[0].count
	}
	for &list in lists {
		destroy(&list, a)
	}
	delete(lists, a)
}

move :: proc(from, to: ^List) {
	from^, to^ = to^, from^
}

sort :: proc(xs: []int) {
	if len(xs) < 2 {
		return
	}
	last := len(xs) - 1
	xs[0], xs[last] = xs[last], xs[0]
	sort(xs[:last])
	sort(xs[1:])
}

sort_names :: proc(names: []string) {
	if len(names) < 2 {
		return
	}
	middle := len(names) / 2
	names[0], names[middle] = names[middle], names[0]
	sort_names(names[:middle])
	sort_names(names[middle:])
}

reverse :: proc(nodes: []^Node, a: Allocator) {
	for i, j := 0, len(nodes) - 1; i < j; i, j = i + 1, j - 1 {
		nodes[i], nodes[j] = nodes[j], nodes[i]
	}
}

destroy_nodes :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
}

parts :: proc(nodes: []^Node, count: int, a: Allocator) {
	reverse(nodes[:count], a)
	reverse(nodes[count:], a)
	part := nodes[:count]
	reverse(part, a)
	if len(part) > 0 {
		part[0].value = 1
		reverse(part[1:], a)
		nodes[0].value = 2
	}
	destroy_nodes(nodes, a)
	delete(nodes, a)
}

dynamic_parts :: proc(a: Allocator) {
	nodes := make([dynamic]^Node, a)
	for _ in 0 ..< 5 {
		n := new(Node, a)
		if n == nil {
			break
		}
		if count := append(&nodes, n); count == 0 {
			free(n, a)
			break
		}
	}
	reverse(nodes[:], a)
	if len(nodes) > 2 {
		reverse(nodes[1:3], a)
		free(pop(&nodes), a)
	}
	destroy_nodes(nodes[:], a)
	delete(nodes)
}

fixed_parts :: proc(a: Allocator) {
	nodes: [4]^Node
	count := 0
	for &n in nodes {
		n = new(Node, a)
		if n == nil {
			break
		}
		count += 1
	}
	_ = count
	numbers := [3]int{3, 2, 1}
	sort(numbers[:])
	sort(numbers[1:])
	names := [3]string{"b", "a", "c"}
	sort_names(names[:])
	sort_names(names[:2])
	if names[0] == "a" {
		numbers[0] = 5
	}
}

reverse_fixed :: proc(nodes: ^[4]^Node, a: Allocator) {
	reverse(nodes[:], a)
	reverse(nodes[1:3], a)
	nodes[0].value = 1
	for n in nodes {
		free(n, a)
	}
}

grow :: proc(xs: ^[dynamic]int, x: int) {
	append(xs, x)
}

rows :: proc(rows: [][dynamic]int) {
	for &row in rows {
		grow(&row, 1)
	}
	for row in rows {
		delete(row)
	}
}

field_of_element :: proc(tables: []Table, a: Allocator) {
	if len(tables) > 0 {
		push(&tables[0].buckets[1], 1, a)
		push(&tables[0].buckets[2], 1, a)
	}
}
