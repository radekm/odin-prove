package owned_fixed_arrays

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	key:  int,
	next: ^Node,
}

Table :: struct {
	count:   int,
	buckets: [8]^Node,
}

Tree :: struct {
	value:    int,
	children: [2]^Tree,
}

Entry :: struct {
	is_used: bool,
	node:    ^Node,
}

Matrix :: struct {
	rows: [2][3]^Node,
}

destroy_list :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

sum_list :: proc(first: ^Node) -> int {
	total := 0
	for n := first; n != nil; n = n.next {
		total += n.key
	}
	return total
}

make_table :: proc(a: Allocator) -> ^Table {
	return new(Table, a)
}

insert :: proc(t: ^Table, key: int, a: Allocator) -> bool {
	n := new(Node, a)
	if n == nil {
		return false
	}
	n.key = key
	i := key % 8
	n.next = t.buckets[i]
	t.buckets[i] = n
	t.count += 1
	return true
}

insert_by_address :: proc(t: ^Table, key: int, a: Allocator) {
	bucket := &t.buckets[key % 8]
	n := new(Node, a)
	if n != nil {
		n.next = bucket^
		bucket^ = n
	}
}

find :: proc(t: ^Table, key: int, a: Allocator) -> ^Node {
	first := t.buckets[key % 8]
	for n := first; n != nil; n = n.next {
		if n.key == key {
			return n
		}
	}
	return nil
}

count :: proc(t: ^Table) -> int {
	total := 0
	for first in t.buckets {
		total += sum_list(first)
	}
	return total
}

use :: proc(t: ^Table, a: Allocator) -> int {
	insert(t, 1, a)
	insert(t, 2, a)
	n := find(t, 1, a)
	if n != nil {
		n.key = 3
	}
	return count(t)
}

destroy_table :: proc(t: ^Table, a: Allocator) {
	for first in t.buckets {
		destroy_list(first, a)
	}
	free(t, a)
}

destroy_by_index :: proc(t: ^Table, a: Allocator) {
	for i in 0 ..< len(t.buckets) {
		destroy_list(t.buckets[i], a)
		t.buckets[i] = nil
	}
}

destroy_by_reference :: proc(t: ^Table, a: Allocator) {
	for &first in t.buckets {
		destroy_list(first, a)
		first = nil
	}
}

local_table :: proc(a: Allocator) {
	t: Table
	insert(&t, 1, a)
	insert(&t, 2, a)
	count(&t)
	destroy_buckets(t.buckets, a)
}

destroy_buckets :: proc(buckets: [8]^Node, a: Allocator) {
	for first in buckets {
		destroy_list(first, a)
	}
}

destroy_rest :: proc(buckets: [8]^Node, start: int, a: Allocator) {
	for i := start; i < 8; i += 1 {
		destroy_list(buckets[i], a)
	}
}

destroy_halves :: proc(buckets: [8]^Node, a: Allocator) {
	for i in 0 ..< 4 {
		destroy_list(buckets[i], a)
	}
	destroy_rest(buckets, 4, a)
}

destroy_tree :: proc(t: ^Tree, a: Allocator) {
	if t != nil {
		for child in t.children {
			destroy_tree(child, a)
		}
		free(t, a)
	}
}

make_tree :: proc(left, right: ^Tree, a: Allocator) -> ^Tree {
	t := new(Tree, a)
	if t == nil {
		destroy_tree(left, a)
		destroy_tree(right, a)
		return nil
	}
	t.children = {left, right}
	return t
}

rotate :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	if t == nil || t.children[0] == nil {
		return t
	}
	left := t.children[0]
	t.children[0] = left.children[1]
	left.children[1] = t
	return left
}

sum_tree :: proc(t: ^Tree) -> int {
	if t == nil {
		return 0
	}
	return t.value + sum_tree(t.children[0]) + sum_tree(t.children[1])
}

use_tree :: proc(a: Allocator) -> int {
	t := make_tree(make_tree(nil, nil, a), nil, a)
	t = rotate(t, a)
	total := sum_tree(t)
	destroy_tree(t, a)
	return total
}

pair :: proc(a: Allocator) -> [2]^Node {
	nodes: [2]^Node
	nodes[0] = new(Node, a)
	nodes[1] = new(Node, a)
	return nodes
}

use_pair :: proc(a: Allocator) {
	nodes := pair(a)
	other := nodes
	if other[0] != nil {
		other[0].key = 1
	}
	nodes[0], nodes[1] = nodes[1], nodes[0]
	free(nodes[0], a)
	free(nodes[1], a)
}

fill :: proc(a: Allocator) {
	nodes: [5]^Node
	for i in 0 ..< 5 {
		nodes[i] = new(Node, a)
	}
	for n in nodes {
		free(n, a)
	}
}

set_entry :: proc(entries: ^[4]Entry, i: int, a: Allocator) {
	if entries[i].is_used {
		free(entries[i].node, a)
		entries[i].is_used = false
		return
	}
	n := new(Node, a)
	if n != nil {
		entries[i] = {is_used = true, node = n}
	}
}

destroy_matrix :: proc(m: ^Matrix, a: Allocator) {
	for row in m.rows {
		for n in row {
			free(n, a)
		}
	}
	free(m, a)
}

change_matrix :: proc(m: ^Matrix, i, j: int, a: Allocator) {
	free(m.rows[i][j], a)
	m.rows[i][j] = new(Node, a)
	m.rows[0], m.rows[1] = m.rows[1], m.rows[0]
}

to_arena :: proc(t: ^Table, a: Allocator) -> ^Table {
	return t
}

tree_to_arena :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	return t
}

look_at_slice :: proc(nodes: []^Node) {
}

use_slice :: proc(nodes: ^[4]^Node, a: Allocator) {
	look_at_slice(nodes[:])
	look_at_slice(nodes[1:3])
	part := nodes[1:]
	if n := part[1]; n != nil {
		n.key = 1
	}
}

Names :: struct {
	names: [2]string,
}

first_name :: proc(names: ^Names, a, b: Allocator) -> string {
	return names.names[0]
}

keep :: proc(nodes: [4]^Node, a: Allocator) {
}

// Elements are known before the call which returns all of them.
read_before_call :: proc(nodes: [4]^Node, a: Allocator) {
	first := nodes[0]
	first.key = 1
	keep(nodes, a)
	free(first, a)
	for i in 1 ..< 4 {
		free(nodes[i], a)
	}
}

destroy_pair :: proc(nodes: [2]^Node, a: Allocator) {
	free(nodes[0], a)
	free(nodes[1], a)
}

pair_from_predicate :: proc(nodes: [2]^Node, a: Allocator) {
	nodes := nodes
	free(nodes[0], a)
	nodes[0] = nil
	destroy_pair(nodes, a)
}

Shape :: struct {
	name:  string,
	nodes: [2]^Node,
}

destroy_shapes :: proc(shapes: []Shape, a: Allocator) {
	for shape in shapes {
		for n in shape.nodes {
			free(n, a)
		}
		delete(shape.name, a)
	}
}
