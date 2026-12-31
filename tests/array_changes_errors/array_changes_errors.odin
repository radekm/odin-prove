package array_changes_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Flags :: struct {
	is_set: [2]bool,
}

Tree :: struct {
	children: [dynamic]^Tree,
}

pointer_after_inject :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	p := &xs[0]
	inject_at(&xs, 0, 1)
	p^ = 1 // ERROR: `p^` isn't proved to be in live memory
}

part_after_assign :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	part := xs[:]
	assign_at(&xs, 10, 1)
	part[0] = 1 // ERROR: `part[0]` isn't proved to be in live memory
}

copy_after_append_nothing :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	ys := xs
	append_nothing(&xs)
	ys[0] = 1 // ERROR: `ys[0]` isn't proved to be in live memory
}

pointer_after_shrink :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	p := &xs[0]
	shrink(&xs)
	p^ = 1 // ERROR: `p^` isn't proved to be in live memory
}

// `inject_at` and `assign_at` can free the memory before they read their arguments.
inject_itself :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	inject_at(&xs, 0, ..xs[:]) // ERROR: `xs[:]` isn't proved to be in live memory
}

inject_copy_of_itself :: proc(a: Allocator) {
	xs := make([dynamic]string, 3, a)
	ys := xs
	inject_at(&xs, 0, ..ys[1:]) // ERROR: `ys[1:]` isn't proved to be in live memory
}

inject_own_text :: proc(a: Allocator) {
	text := make([dynamic]u8, 3, a)
	inject_at(&text, 0, string(text[:])) // ERROR: `string(text[:])` isn't proved to be in live memory
}

assign_itself :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	assign_at(&xs, 1, ..xs[:]) // ERROR: `xs[:]` isn't proved to be in live memory
}

assign_freed_text :: proc(text: ^[dynamic]u8, word: string, a: Allocator) {
	delete(word, a)
	assign_at(text, 1, word) // ERROR: `word` isn't proved to be in live memory
}

shrink_in_arena :: proc(tree: ^Tree, a: Allocator) {
	shrink(&tree.children) // ERROR: such arrays can't shrink
}

inject_in_arena :: proc(tree: ^Tree, a: Allocator) {
	inject_at(&tree.children, 0, tree) // ERROR: such arrays can't grow
}

// Pointers can't move in memory which the caller keeps live, only numbers can.
move_pointers :: proc(xs: [dynamic]^Node) {
	xs := xs
	if len(xs) > 0 {
		ordered_remove(&xs, 0) // ERROR: so just numbers, booleans and enumerations can be stored there
	}
}

remove_live :: proc(xs: ^[dynamic]int) {
	if len(xs) > 0 {
		unordered_remove(xs, 0) // ERROR: just numbers, booleans and enumerations can be stored there
	}
}

remove_after_delete :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	if len(xs) > 0 {
		delete(xs)
		ordered_remove(&xs, 0) // ERROR: aren't proved to be in live memory
	}
}

pop_after_delete :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	delete(xs)
	_, _ = pop_front_safe(&xs) // ERROR: aren't proved to be in live memory
}

remove_from_empty :: proc(a: Allocator) {
	xs := make([dynamic]int, a)
	ordered_remove(&xs, 0) // ERROR: `ordered_remove(&xs, 0)` is always out of bounds
}

remove_outside :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	unordered_remove(&xs, 3) // ERROR: `unordered_remove(&xs, 3)` is always out of bounds
}

remove_negative :: proc(xs: ^[dynamic]int) {
	ordered_remove(xs, -1) // ERROR: `ordered_remove(xs, -1)` is always out of bounds
}

remove_wrong_range :: proc(xs: ^[dynamic]int) {
	remove_range(xs, 2, 1) // ERROR: `remove_range(xs, 2, 1)` is always out of bounds
}

remove_long_range :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	remove_range(&xs, 0, 4) // ERROR: `remove_range(&xs, 0, 4)` is always out of bounds
}

pop_front_empty :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, a)
	return pop_front(&xs) // ERROR: `pop_front(&xs)` always fails, because the array is empty
}

inject_negative :: proc(xs: ^[dynamic]int) {
	inject_at(xs, -1, 1) // ERROR: `inject_at(xs, -1, 1)` is always out of bounds
}

// The removed element can be the freed one.
freed_after_remove :: proc(a: Allocator) -> int {
	xs := make([dynamic]^Node, a)
	n := new(Node, a)
	append(&xs, n, nil)
	free(n, a)
	if len(xs) > 0 {
		ordered_remove(&xs, 0)
	}
	if len(xs) == 0 {
		return 0
	}
	n = pop(&xs)
	return n.value if n != nil else 0 // ERROR: `n.value` isn't proved to be in live memory
}

freed_after_pop :: proc(a: Allocator) -> int {
	xs := make([dynamic]^Node, a)
	n := new(Node, a)
	inject_at(&xs, 0, n)
	free(n, a)
	m, _ := pop_front_safe(&xs)
	return m.value if m != nil else 0 // ERROR: `m.value` isn't proved to be in live memory
}

injected_words :: proc(word: string, words: []string, a: Allocator) -> (xs: [dynamic]string) {
	xs = make([dynamic]string, a)
	inject_at(&xs, 0, ..words)
	return // ERROR: but `xs[_] via word` isn't proved
}

first_of :: proc(xs: ^[dynamic]^Node) -> ^^Node {
	return &xs[0]
}

borrowed_after_remove :: proc(xs: ^[dynamic]^Node) {
	p := first_of(xs)
	ordered_remove(xs, 0)
	_ = p^ // ERROR: `p^` isn't proved to be in live memory
}

first_of_copy :: proc(xs: [dynamic]^Node) -> ^^Node {
	return &xs[0]
}

borrowed_from_local :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]^Node, a)
	append(&xs, n, nil)
	p := first_of_copy(xs)
	ordered_remove(&xs, 0)
	_ = p^ // ERROR: `p^` isn't proved to be in live memory
}

garbage_pointers :: proc(a: Allocator) {
	xs := make([dynamic]^Node, 3, a)
	non_zero_resize(&xs, 10) // ERROR: elements of type `^Node` which aren't zeroed aren't supported
}

garbage_booleans :: proc(a: Allocator) {
	xs := non_zero_make([dynamic]Flags, 3, a) // ERROR: elements of type `Flags` which aren't zeroed aren't supported
	ys := non_zero_make([]bool, 3, a) // ERROR: elements of type `bool` which aren't zeroed aren't supported
}

// Allocations can fail.
failed_inject :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, a)
	inject_at(&xs, 0, 1)
	if len(xs) == 0 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

failed_append_nothing :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, a)
	append_nothing(&xs)
	if len(xs) == 0 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

shorter_after_shrink :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, 3, a)
	if len(xs) == 3 {
		shrink(&xs, 1)
		if len(xs) != 3 {
			free(n, a)
		}
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

lost_by_shrink :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, 3, a)
	if xs != nil {
		shrink(&xs, 0)
		if xs == nil {
			free(n, a)
		}
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

failed_pop_safe :: proc(xs: ^[dynamic]int, n: ^Node, a: Allocator) {
	if _, ok := pop_safe(xs); !ok {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

remove_nothing :: proc(xs: ^[dynamic]int, n: ^Node, a: Allocator) {
	if len(xs) == 0 {
		remove_range(xs, 0, 0)
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

// A negative index or nothing to assign, so `xs` isn't read.
assign_through_nil :: proc(xs: ^[dynamic]int, i: int, n: ^Node, a: Allocator) {
	assign_at(xs, i, 1)
	if xs == nil {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

assign_nothing_through_nil :: proc(xs: ^[dynamic]int, ys: []int, n: ^Node, a: Allocator) {
	assign_at(xs, 0, ..ys)
	if xs == nil {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

inject_through_nil :: proc(xs: ^[dynamic]int, n: ^Node, a: Allocator) {
	inject_at(xs, 0, 1)
	if xs == nil {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

// The size overflows, so the array stays without an allocator.
inject_too_far :: proc(scratch: Allocator) {
	xs: [dynamic]int
	{
		context.allocator = scratch
		inject_at(&xs, max(i64), 1)
	}
	append(&xs, 1) // ERROR: `append(&xs, 1)` would allocate from the new `context.allocator`
}

take :: proc(xs: [dynamic]int, a: Allocator) {
	delete(xs)
}

shrunk_without_allocator :: proc(a: Allocator) {
	xs: [dynamic]int
	{
		context.allocator = a
		shrink(&xs, 5)
	}
	append(&xs, 1)
	take(xs, a) // ERROR: isn't proved that `xs` uses allocator `a`
}

missing_invariant :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	for _ in 0 ..< 3 {
		if len(xs) > 0 {
			ordered_remove(&xs, 0) // ERROR: the loop changes `xs`, so an invariant like `owns xs` is needed
		}
	}
}

index_with_remove :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, 3, a)
	return xs[pop_front(&xs)] // ERROR: `xs` may be changed by the call in its index
}
