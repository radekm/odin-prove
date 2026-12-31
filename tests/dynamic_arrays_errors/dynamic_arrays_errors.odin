package dynamic_arrays_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

State :: struct {
	items: [dynamic]int,
	other: [dynamic]int,
}

Tree :: struct {
	children: [dynamic]^Tree,
}

global: [dynamic]int

push :: proc(xs: ^[dynamic]int, x: int) {
	append(xs, x)
}

push_from :: proc(xs: ^[dynamic]int, x: int, a: Allocator) {
	append(xs, x)
}

take :: proc(xs: [dynamic]int) {
	delete(xs)
}

take_slice :: proc(xs: []int, a: Allocator) {
	delete(xs, a)
}

read :: proc(xs: [dynamic]int) -> int {
	return len(xs)
}

element_after_append :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	p := &xs[0]
	append(&xs, 1)
	p^ = 1 // ERROR: `p^` isn't proved to be in live memory
}

part_after_reserve :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	s := xs[:]
	reserve(&xs, 10)
	s[0] = 1 // ERROR: `s[0]` isn't proved to be in live memory
}

copy_after_resize :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	ys := xs
	resize(&xs, 10)
	ys[0] = 1 // ERROR: `ys[0]` isn't proved to be in live memory
}

append_to_copy :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	ys := xs
	append(&ys, 1)
	delete(xs) // ERROR: `delete(xs)` needs `owns xs`, which isn't proved
}

delete_twice :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	delete(xs)
	delete(xs) // ERROR: `delete(xs)` needs `owns xs`, which isn't proved
}

append_after_delete :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	delete(xs)
	append(&xs, 1) // ERROR: `append(&xs, 1)` needs `owns xs`, which isn't proved
}

delete_part :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	take_slice(xs[:], a) // ERROR: `take_slice` requires `owns xs from a`, but `owns xs[:] from a` isn't proved
}

string_after_append :: proc(a: Allocator) -> u8 {
	b := make([dynamic]u8, 3, a)
	s := string(b[:])
	append(&b, "abc")
	return s[0] // ERROR: `s[0]` isn't proved to be in live memory
}

append_freed_string :: proc(s: string, b: ^[dynamic]u8, a: Allocator) {
	delete(s, a)
	append(b, s) // ERROR: `s` isn't proved to be in live memory
}

append_freed_slice :: proc(rows: []string, b: ^[dynamic]string, a: Allocator) {
	delete(rows, a)
	append(b, ..rows) // ERROR: elements of `rows` aren't proved to be in live memory
}

append_unowned :: proc(xs: ^[dynamic]int) {
	append(xs, 1) // ERROR: `append(xs, 1)` needs `owns xs^`, which isn't proved
}

clear_live :: proc(xs: ^[dynamic]int) {
	clear(xs) // ERROR: just numbers, booleans and enumerations can be stored there
}

append_to_parameter :: proc(xs: [dynamic]int) {
	xs := xs
	append(&xs, 1) // ERROR: only `live xs` is, and such arrays can't grow
}

append_in_arena :: proc(tree: ^Tree) {
	append(&tree.children, nil) // ERROR: `append(&tree.children, nil)` needs `owns tree.children`, which isn't proved
}

append_to_global :: proc() {
	append(&global, 1) // ERROR: `append(&global, 1)` needs `owns global`, which isn't proved
}

changed_context :: proc(xs: ^[dynamic]int, b: Allocator) {
	context.allocator = b
	append(xs, 1) // ERROR: `append(xs, 1)` would allocate from the new `context.allocator`
}

changed_context_zero :: proc(b: Allocator) -> (xs: [dynamic]int) {
	context.allocator = b
	append(&xs, 1)
	return // ERROR: isn't proved that `xs` uses allocator `context.allocator`
}

pass_with_changed_context :: proc(b: Allocator) {
	xs: [dynamic]int
	context.allocator = b
	push_from(&xs, 1, b)
	ys: [dynamic]int
	push_from(&ys, 1, context.temp_allocator) // ERROR: isn't proved that `xs^` uses allocator `a`
}

wrong_allocator :: proc(a: Allocator) -> [dynamic]int {
	return make([dynamic]int, a) // ERROR: isn't proved that `return` uses allocator `context.allocator`
}

zero_value_from_other :: proc(a: Allocator) -> [dynamic]int {
	return {} // ERROR: isn't proved that `return` uses allocator `a`
}

forget :: proc(xs: ^[dynamic]int) {
}

forgotten_allocator :: proc(a: Allocator) -> (xs: [dynamic]int) {
	xs = make([dynamic]int, a)
	forget(&xs)
	return // ERROR: isn't proved that `xs` uses allocator `a`
}

after_reset :: proc(scratch: Allocator) {
	xs := make([dynamic]int, 3, scratch)
	free_all(scratch)
	append(&xs, 1) // ERROR: `append(&xs, 1)` needs `owns xs`, which isn't proved
}

unknown_after_reset :: proc(xs: [dynamic]int, scratch: Allocator) {
	free_all(scratch)
	delete(xs) // ERROR: `delete(xs)` needs `owns xs`, which isn't proved
}

context_after_reset :: proc(scratch: Allocator) -> int {
	xs: [dynamic]int
	append(&xs, 1)
	free_all(scratch)
	return xs[0] // ERROR: `xs[0]` isn't proved to be in live memory
}

keep_arena :: proc(scratch: Allocator) {
}

give_arena :: proc(scratch: Allocator) {
	xs := make([dynamic]int, scratch)
	keep_arena(scratch)
	append(&xs, 1) // ERROR: `append(&xs, 1)` uses `scratch`, but `arena(scratch)` isn't owned here
}

always_empty :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, a)
	return pop(&xs) // ERROR: `pop(&xs)` always fails, because the array is empty
}

out_of_bounds :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, 3, a)
	clear(&xs)
	return xs[0] // ERROR: `xs[0]` is always out of bounds
}

index_with_pop :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, 3, a)
	return xs[pop(&xs)] // ERROR: `xs` may be changed by the call in its index
}

part_with_append :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	_ = xs[append(&xs, 1):] // ERROR: `xs` may be changed by the call in its index
}

store_to_old_element :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	xs[0] = append(&xs, 1) // ERROR: `xs[0]` isn't proved to be in live memory
}

reference_in_loop :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	for &x in xs {
		append(&xs, 1)
		x = 1 // ERROR: `x` isn't proved to be in live memory
	}
	delete(xs)
}

delete_in_loop :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	for x in xs { // ERROR: elements of `xs` aren't proved to be in live memory
		delete(xs)
	}
}

missing_invariant :: proc(a: Allocator) {
	xs := make([dynamic]int, a)
	for i in 0 ..< 3 {
		append(&xs, i) // ERROR: the loop changes `xs`, so an invariant like `owns xs` is needed
	}
}

freed_element :: proc(a: Allocator) -> int {
	xs := make([dynamic]^Node, a)
	n := new(Node, a)
	append(&xs, n)
	free(n, a)
	n = pop(&xs)
	return n.value if n != nil else 0 // ERROR: `n.value` isn't proved to be in live memory
}

appended_from_other :: proc(names: ^[dynamic]string, name, other: string) {
	append(names, other)
} // ERROR: but `live names^[_] from name` isn't proved

freed_word :: proc(word: string, a: Allocator) -> int {
	words := make([dynamic]string, a)
	append(&words, word)
	delete(word, a)
	return len(words[0]) + int(words[0][0]) // ERROR: `words[0][0]` isn't proved to be in live memory
}

look :: proc(xs: [dynamic]int, a: Allocator) {
}

// `ys` has no elements, but it's the same memory as `xs`.
empty_copy :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, 3, a)
	ys := xs
	clear(&ys)
	delete(xs)
	look(ys, a) // ERROR: `look` requires `xs in a`, but `ys in a` isn't proved
	return xs[0]
}

need_slice :: proc(xs: []int, a: Allocator) {
}

// Memory of an array which may be `nil` says nothing about slices.
nil_slice :: proc(a: Allocator) {
	xs := make([dynamic]int, 0, 3, a)
	if xs == nil {
		need_slice(nil, a) // ERROR: `need_slice` requires `owns xs from a`
	}
}

need_two :: proc(xs, ys: [dynamic]int) {
}

same_twice :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	need_two(xs, xs) // ERROR: `need_two` requires `owns xs and owns ys`
}

need_state :: proc(s: ^State, a: Allocator) {
}

// The predicate was created with another `context.allocator`.
predicate_context :: proc(s: ^State, a, b: Allocator) {
	need_state(s, a)
	context.allocator = b
	append(&s.items, 1) // ERROR: `append(&s.items, 1)` would allocate from the new `context.allocator`
}

predicate_other_context :: proc(s: ^State, a, b: Allocator) {
	context.allocator = b
	need_state(s, a) // ERROR: `need_state` requires `owns s and state(s^, a)`
}

need_nil :: proc(xs: ^[dynamic]int) {
	append(xs, 1)
	if xs == nil {
		x: ^int
		free(new(int))
		y := new(int)
		free(y)
		free(y) // ERROR: `free(y)` needs `owns y from context.allocator`, which isn't proved
		_ = x
	}
}

append_arena_pointer :: proc(tree: ^Tree, xs: ^[dynamic]^Tree, a: Allocator) {
	append(xs, tree)
	tree.children = xs^ // ERROR: only `owns xs^ from context.allocator` is
}

result_after_append :: proc(s: ^State) -> int {
	first := &s.items[0]
	append(&s.other, 1)
	first^ = 1
	append(&s.items, 1)
	return first^ // ERROR: `first^` isn't proved to be in live memory
}

borrowed_after_append :: proc(a: Allocator) -> int {
	xs := make([dynamic]int, 3, a)
	p := first_of(xs)
	p^ = 1
	append(&xs, 1)
	return p^ // ERROR: `p^` isn't proved to be in live memory
}

first_of :: proc(xs: [dynamic]int) -> ^int {
	return &xs[0]
}

// Allocations can fail.
failed_append :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, a)
	append(&xs, 1)
	if len(xs) == 0 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

failed_make :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, 3, a)
	if xs == nil {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

failed_resize :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, a)
	resize(&xs, 3)
	if len(xs) != 3 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

failed_reserve :: proc(n: ^Node, a: Allocator) {
	xs := make([dynamic]int, a)
	reserve(&xs, 3)
	if cap(xs) < 3 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

// `reserve` sets the allocator.
reserve_in_arena :: proc(scratch: Allocator) -> int {
	xs: [dynamic]int
	{
		context.allocator = scratch
		reserve(&xs, 3)
	}
	append(&xs, 1)
	free_all(scratch)
	return xs[0] // ERROR: `xs[0]` isn't proved to be in live memory
}

// An empty part doesn't have to be `nil`, but nothing says that there is an element.
append_empty_part :: proc(n: ^Node, xs: []string, a: Allocator) {
	ys := make([dynamic]string, a)
	append(&ys, ..xs)
	if len(ys) == 0 {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}

appended_slice_elements :: proc(word: string, a: Allocator) -> int {
	words := make([]string, 1, a)
	if words == nil {
		return 0
	}
	words[0] = word
	all := make([dynamic]string, a)
	append(&all, ..words)
	delete(word, a)
	return int(all[0][0]) // ERROR: `all[0][0]` isn't proved to be in live memory
}

append_nil_slice :: proc(n: ^Node, xs: []string, a: Allocator) {
	ys := make([dynamic]string, a)
	append(&ys, ..xs)
	if xs == nil {
		free(n, a)
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
}
