package each_predicates

import "base:runtime"

Allocator :: runtime.Allocator

Tree :: struct {
	name:     string,
	value:    int,
	children: []^Tree,
}

Node :: struct {
	value: int,
}

destroy :: proc(t: ^Tree, a: Allocator) {
	if t == nil {
		return
	}
	for c in t.children {
		destroy(c, a)
	}
	delete(t.children, a)
	delete(t.name, a)
	free(t, a)
}

sum :: proc(t: ^Tree) -> int {
	if t == nil {
		return 0
	}
	total := t.value
	for c in t.children {
		total += sum(c)
	}
	return total
}

sum_owned :: proc(t: ^Tree, a: Allocator) -> int {
	return sum(t)
}

increment :: proc(t: ^Tree, a: Allocator) {
	if t == nil {
		return
	}
	t.value += 1
	for c in t.children {
		increment(c, a)
	}
}

leaf :: proc(a: Allocator) -> ^Tree {
	t := new(Tree, a)
	return t
}

pair :: proc(x, y: ^Tree, a: Allocator) -> ^Tree {
	t := new(Tree, a)
	if t == nil {
		destroy(x, a)
		destroy(y, a)
		return nil
	}
	t.children = make([]^Tree, 2, a)
	if len(t.children) < 2 {
		destroy(x, a)
		destroy(y, a)
		return t
	}
	t.children[0] = x
	t.children[1] = y
	return t
}

first_child :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	if t == nil || len(t.children) == 0 {
		return nil
	}
	return t.children[0]
}

destroy_rows :: proc(rows: [][]^Node, a: Allocator) {
	for row in rows {
		for n in row {
			free(n, a)
		}
		delete(row, a)
	}
	delete(rows, a)
}

destroy_rows_by_predicate :: proc(rows: [][]^Node, a: Allocator) {
	for row in rows {
		for n in row {
			free(n, a)
		}
		delete(row, a)
	}
	delete(rows, a)
}

convert :: proc(rows: [][]^Node, a: Allocator) {
	destroy_rows(rows, a)
}

convert_back :: proc(rows: [][]^Node, a: Allocator) {
	destroy_rows_by_predicate(rows, a)
}

// Structures can be nested directly too.
Forest :: struct {
	name:    string,
	forests: []Forest,
}

destroy_forest :: proc(f: Forest, a: Allocator) {
	for other in f.forests {
		destroy_forest(other, a)
	}
	delete(f.forests, a)
	delete(f.name, a)
}

look_at_forest :: proc(f: Forest) -> int {
	total := len(f.name)
	for other in f.forests {
		total += look_at_forest(other)
	}
	return total
}

use_forest :: proc(f: Forest, a: Allocator) {
	look_at_forest(f)
	destroy_forest(f, a)
}

Stack :: struct {
	count: int,
	items: []^Node,
}

push :: proc(s: ^Stack, n: ^Node, a: Allocator) -> bool {
	if s.count >= len(s.items) {
		return false
	}
	s.items[s.count] = n
	s.count += 1
	return true
}

pop_item :: proc(s: ^Stack, a: Allocator) -> ^Node {
	if s.count <= 0 {
		return nil
	}
	s.count -= 1
	n := s.items[s.count]
	return n
}

use_stack :: proc(s: ^Stack, a: Allocator) {
	n := pop_item(s, a)
	if n != nil {
		n.value += 1
		if !push(s, n, a) {
			free(n, a)
		}
	}
}

Table :: struct {
	buckets: [dynamic][dynamic]^Node,
}

add_bucket :: proc(t: ^Table, a: Allocator) {
	bucket := make([dynamic]^Node, a)
	n := new(Node, a)
	if n != nil && append(&bucket, n) == 0 {
		free(n, a)
	}
	if append(&t.buckets, bucket) == 0 {
		for other in bucket {
			free(other, a)
		}
		delete(bucket)
	}
}

destroy_table :: proc(t: ^Table, a: Allocator) {
	for bucket in t.buckets {
		for n in bucket {
			free(n, a)
		}
		delete(bucket)
	}
	delete(t.buckets)
}

// Strings are from another allocator and nothing else is said about them.
Names :: struct {
	list: []string,
}

first_name :: proc(names: ^Names, a, b: Allocator) -> string {
	return names.list[0] if len(names.list) > 0 else ""
}

find_row :: proc(rows: [][]^Node, a: Allocator) -> ^Node {
	for row in rows {
		for n in row {
			if n.value == 1 {
				return n
			}
		}
	}
	return nil
}

change_rows :: proc(rows: [][]^Node, i, j: int, a: Allocator) {
	rows[i][j], rows[j][i] = rows[j][i], rows[i][j]
	rows[i], rows[j] = rows[j], rows[i]
	n := rows[i][j]
	rows[i][j] = new(Node, a)
	if rows[i][j] == nil {
		rows[i][j] = n
	} else {
		free(n, a)
	}
}
