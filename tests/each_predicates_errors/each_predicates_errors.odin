package each_predicates_errors

import "base:runtime"

Allocator :: runtime.Allocator

Tree :: struct {
	value:    int,
	children: []^Tree,
}

Node :: struct {
	value: int,
	next:  ^Node,
}

Stack :: struct {
	count: int,
	items: []^Node,
}

destroy :: proc(t: ^Tree, a: Allocator) {
	if t != nil {
		for c in t.children {
			destroy(c, a)
		}
		delete(t.children, a)
		free(t, a)
	}
}

look :: proc(n: ^Node) {
}

look_at_stack :: proc(s: ^Stack) {
}

bad_destroy_twice :: proc(t: ^Tree, a: Allocator) {
	if t != nil {
		for c in t.children {
			destroy(c, a)
			destroy(c, a) // ERROR: `destroy` requires `tree(t, a)`
		}
		delete(t.children, a)
		free(t, a)
	}
}

bad_children_first :: proc(t: ^Tree, a: Allocator) {
	if t != nil {
		children := t.children
		delete(t.children, a)
		free(t, a)
		for c in children { // ERROR: elements of `children` aren't proved to be in live memory
			destroy(c, a)
		}
	}
}

bad_shared_child :: proc(c: ^Tree, a: Allocator) -> ^Tree {
	t := new(Tree, a)
	if t == nil {
		destroy(c, a)
		return nil
	}
	t.children = make([]^Tree, 2, a)
	if len(t.children) == 2 {
		t.children[0] = c
		t.children[1] = c
	} else {
		destroy(c, a)
	}
	return t // ERROR: for element `t.children[1]`, but `owns c from a` isn't proved
}

bad_cycle :: proc(a: Allocator) -> ^Tree {
	t := new(Tree, a)
	if t != nil {
		t.children = make([]^Tree, 1, a)
		if len(t.children) == 1 {
			t.children[0] = t
		}
	}
	return t // ERROR: isn't proved
}

bad_other_allocator :: proc(rows: [][]^Node, a, b: Allocator) {
	destroy_rows(rows, a) // ERROR: isn't proved, only `owns ? from b` is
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

bad_row_first :: proc(rows: [][]^Node, a: Allocator) {
	for row in rows {
		delete(row, a)
		for n in row { // ERROR: elements of `row` aren't proved to be in live memory
			free(n, a)
		}
	}
}

bad_same_rows :: proc(rows: [][]^Node, a: Allocator) {
	if len(rows) > 1 {
		rows[0] = rows[1]
	}
} // ERROR: for element `rows[1]`, but nothing is known about

bad_other_row :: proc(rows: [][]^Node, i, j, k: int, a: Allocator) {
	n := rows[i][k]
	free(rows[j][k], a)
	look(n) // ERROR: `n` isn't proved to be in live memory
}

// The bound is in memory which somebody else can change.
count_items :: proc(s: ^Stack, a: Allocator) -> ^int {
	return &s.count
}

bad_changed_bound :: proc(s: ^Stack, a: Allocator) {
	count := count_items(s, a)
	count^ += 1
} // ERROR: `bad_changed_bound` ensures `stack(s, a)`

bad_live_bound :: proc(s: ^Stack, a: Allocator) {
	look_at_stack(s) // ERROR: `s.items[_]` isn't proved to be in live memory
}

// Nothing says what is in the last items.
bad_part :: proc(s: ^Stack, a: Allocator) {
	for n in s.items {
		look(n) // ERROR: isn't proved to be in live memory
	}
}

bad_reset :: proc(rows: [][]^Node, a, b: Allocator) {
	free_all(b)
	for row in rows { // ERROR: `rows[_]` isn't proved to be in live memory
		for n in row {
			look(n)
		}
	}
}

// `next` isn't mentioned, so it can't be read by others.
bad_unmentioned :: proc(rows: [][]^Node, a: Allocator) {
	look(rows[0][0]) // ERROR: isn't proved to be in live memory
}

look_at_rows :: proc(rows: [][]^Node) {
}

bad_unmentioned_rows :: proc(rows: [][]^Node, a: Allocator) {
	look_at_rows(rows) // ERROR: doesn't say it about all pointers in the elements `x`
}

look_at_nodes :: proc(nodes: []^Node) {
}

bad_live_part :: proc(nodes: []^Node, count: int, a: Allocator) {
	look_at_nodes(nodes) // ERROR: isn't proved to be in live memory
}

look_at_parts :: proc(rows: [][]^Node, count: int, a: Allocator) {
}

bad_inner_bound :: proc(rows: [][]^Node, i, j: int, a: Allocator) {
	look_at_parts(rows, i, a)
	look_at_parts(rows, j, a) // ERROR: for elements from `rows[0]`
}
