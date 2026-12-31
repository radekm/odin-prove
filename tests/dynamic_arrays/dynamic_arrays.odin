package dynamic_arrays

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

State :: struct {
	items: [dynamic]int,
	names: [dynamic]string,
	count: int,
}

Tree :: struct {
	name:     string,
	children: [dynamic]^Tree,
}

push :: proc(xs: ^[dynamic]int, x: int, a: Allocator) {
	append(xs, x)
}

push_unknown :: proc(xs: ^[dynamic]int, x: int) {
	append(xs, x)
}

push_context :: proc(xs: ^[dynamic]int, x: int) {
	append(xs, x)
}

numbers :: proc(n: int, a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	for i in 0 ..< n {
		append(&xs, i)
	}
	return xs
}

with_length :: proc(a: Allocator) -> (xs: [dynamic]int, err: runtime.Allocator_Error) {
	xs = make([dynamic]int, 5, a)
	xs[4] = 1
	reserve(&xs, 10) or_return
	resize(&xs, 7) or_return
	return
}

use :: proc(a: Allocator) -> int {
	xs := numbers(3, a)
	defer delete(xs)
	push(&xs, 4, a)
	append(&xs, xs[0], 5, pop(&xs))
	total := len(xs) + cap(xs)
	for x in xs {
		total += x
	}
	for &x in xs[1:] {
		x += 1
	}
	for len(xs) > 0 {
		total += pop(&xs)
	}
	clear(&xs)
	return total
}

zero_value :: proc() -> int {
	xs: [dynamic]int
	push_context(&xs, 1)
	append(&xs, 1, 2, 3)
	x := xs[1]
	delete(xs)
	xs = nil
	append(&xs, 1)
	delete(xs)
	return x
}

return_zero_value :: proc() -> [dynamic]int {
	xs: [dynamic]int
	return xs
}

delete_unknown :: proc(a: Allocator) {
	xs := make([dynamic]int, a)
	push_unknown(&xs, 1)
	delete(xs)
}

check_nil :: proc(a: Allocator) {
	xs := make([dynamic]int, a)
	if xs == nil {
		append(&xs, 1)
	}
	delete(xs)
}

// The pointer can be `nil`, then `append` does nothing.
maybe_push :: proc(xs: ^[dynamic]int) {
	append(xs, 1)
	clear(xs)
}

add_item :: proc(s: ^State, x: int, name: string) {
	append(&s.items, x)
	append(&s.names, name)
	s.count += 1
}

use_state :: proc(name: string) -> int {
	s: State
	defer delete(s.items)
	defer delete(s.names)
	add_item(&s, 1, "a")
	add_item(&s, 2, name)
	return len(s.names[1])
}

// `append` in the body is visible in the next iteration, `for` reads the array again.
grow_while_iterating :: proc(a: Allocator) {
	xs := make([dynamic]int, 1, a)
	for x in xs {
		if x < 10 {
			append(&xs, x + 1)
		}
	}
	for x in xs[:] {
		_ = x
	}
	delete(xs)
}

grow_field :: proc(s: ^State) {
	for x in s.items {
		append(&s.items, x)
	}
	for i := 0; i < 10; i += 1 {
		append(&s.items, i)
	}
}

join :: proc(names: []string, a: Allocator) -> string {
	b := make([dynamic]u8, 0, 16, a)
	for name, i in names {
		if i > 0 {
			append(&b, ", ")
		}
		append(&b, name)
		append(&b, '.')
	}
	append(&b, ..b[:])
	return string(b[:])
}

words :: proc(s: string, a: Allocator) -> [dynamic]string {
	res := make([dynamic]string, a)
	start := 0
	for i in 0 ..< len(s) {
		if s[i] == ' ' {
			append(&res, s[start:i])
			start = i + 1
		}
	}
	return res
}

copy_words :: proc(s: string, a: Allocator) -> int {
	parts := words(s, a)
	all := make([dynamic]string, a)
	append(&all, ..parts[:])
	append(&all, "end")
	delete(parts)
	n := len(all[0])
	delete(all)
	return n
}

// In an arena an array can grow while it's owned.
make_tree :: proc(name: string, count: int, a: Allocator) -> ^Tree {
	tree := new(Tree, a)
	if tree == nil {
		return nil
	}
	children := make([dynamic]^Tree, a)
	for i in 0 ..< count {
		append(&children, new(Tree, a))
	}
	tree.name = name
	tree.children = children
	return tree
}

count_tree :: proc(tree: ^Tree) -> int {
	total := 1
	for child in tree.children {
		if child != nil {
			total += count_tree(child)
		}
	}
	return total
}

rename_tree :: proc(tree: ^Tree, a: Allocator) {
	if len(tree.children) > 0 {
		tree.children[0] = tree
		_ = pop(&tree.children)
		clear(&tree.children)
	}
}

last :: proc(xs: [dynamic]string) -> string {
	return xs[len(xs) - 1]
}

last_of_pointer :: proc(xs: ^[dynamic]string) -> string {
	return xs[len(xs) - 1]
}

new_state :: proc(a: Allocator) -> State {
	return State{items = make([dynamic]int, a), names = make([dynamic]string, a)}
}

destroy_state :: proc(s: ^State) {
	delete(s.items)
	delete(s.names)
	s^ = {}
}

use_predicate :: proc(a: Allocator) {
	s := new_state(a)
	append(&s.items, 1)
	fill_state(&s, a)
	destroy_state(&s)
}

fill_state :: proc(s: ^State, a: Allocator) {
	for i in 0 ..< 3 {
		append(&s.items, i)
	}
}

zero_predicate :: proc() {
	s: State
	a := context.allocator
	fill_state(&s, a)
	destroy_state(&s)
}

changed_context :: proc(xs: ^[dynamic]int, b: Allocator) {
	append(xs, 1)
	ys := make([dynamic]int, b)
	context.allocator = b
	append(xs, 1) // it already has an allocator
	append(&ys, 1)
	delete(ys)
}

reuse_after_reset :: proc(scratch: Allocator) {
	xs := make([dynamic]int, scratch)
	for i in 0 ..< 3 {
		append(&xs, i)
		free_all(scratch)
		xs = make([dynamic]int, scratch)
	}
	append(&xs, 1)
}

arrays_of_slices :: proc(xs: []int, a: Allocator) -> int {
	rows := make([dynamic][]int, a)
	append(&rows, xs, xs[:0])
	append(&rows, rows[0])
	n := len(rows[2])
	delete(rows)
	return n
}
