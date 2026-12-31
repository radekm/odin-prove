package array_changes

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

Point :: struct {
	x, y: int,
}

Tree :: struct {
	children: [dynamic]^Tree,
}

numbers :: proc(a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	append(&xs, 1, 2, 3, 4)
	return xs
}

remove :: proc(xs: ^[dynamic]int) {
	if len(xs) > 0 {
		ordered_remove(xs, 0)
	}
	if len(xs) > 1 {
		unordered_remove(xs, 1)
	}
	if len(xs) > 2 {
		remove_range(xs, 1, 3)
	}
	remove_range(xs, 0, 0)
}

// The memory stays where it was.
keep_pointers :: proc(a: Allocator) {
	xs := numbers(a)
	if len(xs) < 4 {
		return
	}
	first, part, old := &xs[0], xs[1:], xs
	ordered_remove(&xs, 0)
	unordered_remove(&xs, 0)
	remove_range(&xs, 0, 1)
	_ = pop_front(&xs)
	_, _ = pop_front_safe(&xs)
	_, _ = pop_safe(&xs)
	first^ = 1
	part[0] = 2
	old[1] = 3
	delete(xs)
}

queue :: proc(words: []string, a: Allocator) -> int {
	xs := make([dynamic]string, a)
	defer delete(xs)
	append(&xs, ..words)
	total := 0
	for len(xs) > 0 {
		total += len(pop_front(&xs))
	}
	append(&xs, ..words)
	for word in pop_safe(&xs) {
		total += int(word[0])
	}
	for {
		word := pop_front_safe(&xs) or_break
		total += int(word[0])
	}
	return total
}

// Nothing is known about the array when it's empty.
last_or_zero :: proc(xs: ^[dynamic]^Node) -> int {
	n, ok := pop_safe(xs)
	if !ok {
		return n.value if n != nil else 0
	}
	return 1
}

insert :: proc(a: Allocator) -> int {
	xs := numbers(a)
	defer delete(xs)
	inject_at(&xs, 0, 5)
	inject_at(&xs, 1, 6, 7)
	inject_at(&xs, 10, 1)
	assign_at(&xs, 20, xs[0] if len(xs) > 0 else 0)
	assign_at(&xs, 1, 2, 3)
	append_nothing(&xs)
	total := 0
	for x in xs {
		total += x
	}
	return total
}

insert_all :: proc(xs: ^[dynamic]string, words: []string, text: ^[dynamic]u8, word: string) {
	inject_at(xs, 0, ..words)
	assign_at(xs, 3, ..words)
	inject_at(xs, 1, word)
	inject_at(text, 0, word)
	assign_at(text, 0, word)
	non_zero_append(xs, word, word)
	non_zero_append(xs, ..words)
	non_zero_append(text, word)
}

checked :: proc(a: Allocator) -> (xs: [dynamic]int, err: runtime.Allocator_Error) {
	xs = make([dynamic]int, a)
	inject_at(&xs, 0, 1) or_return
	_ = xs[0]
	inject_at(&xs, 5, 1) or_return
	_ = xs[5]
	ok := assign_at(&xs, 7, 1)
	if ok {
		_ = xs[7]
	}
	append_nothing(&xs) or_return
	return
}

through_nil :: proc(xs: ^[dynamic]int, empty: []int) {
	inject_at(xs, 0, 1)
	assign_at(xs, -1, 1)
	assign_at(xs, 0, ..empty[:0])
	append_nothing(xs)
	shrink(xs)
}

shrink_all :: proc(a: Allocator) -> int {
	xs := numbers(a)
	shrink(&xs)
	shrink(&xs, 2)
	did_shrink, err := shrink(&xs, 0)
	if did_shrink && err == nil {
		append(&xs, 1)
	}
	reserve(&xs, 100)
	non_zero_reserve(&xs, 200)
	if len(xs) > 0 {
		shrink(&xs)
		xs[0] = 1
	}
	n := len(xs)
	delete(xs)
	return n
}

zero_values :: proc() {
	xs, ys, zs: [dynamic]int
	shrink(&xs)
	inject_at(&ys, 3, 1)
	assign_at(&zs, 3, 1)
	delete(xs)
	delete(ys)
	delete(zs)
}

not_zeroed :: proc(a: Allocator) {
	xs := non_zero_make([dynamic]int, 10, a)
	ys := non_zero_make([dynamic]Point, 5, 10, a)
	zs := non_zero_make([]u8, 10, a)
	non_zero_resize(&xs, 20)
	if len(xs) > 0 && len(ys) > 0 && len(zs) > 0 {
		xs[0], ys[0].x, zs[0] = 1, 2, 3
	}
	delete(xs)
	delete(ys)
	delete(zs, a)
}

// Only the array is changed, elements stay in the arena.
remove_child :: proc(tree: ^Tree, i: int, a: Allocator) -> ^Tree {
	child := tree.children[i]
	ordered_remove(&tree.children, i)
	return child
}

remove_in_loop :: proc(xs: ^[dynamic]int) {
	for x, i in xs^ {
		if x == 0 {
			ordered_remove(xs, i)
		}
	}
	for i := 0; i < len(xs); {
		if xs[i] == 1 {
			unordered_remove(xs, i)
		} else {
			i += 1
		}
	}
}

words :: proc(s: string, a: Allocator) -> [dynamic]string {
	res := make([dynamic]string, a)
	for i in 0 ..< len(s) {
		inject_at(&res, 0, s[i:])
	}
	if len(res) > 0 {
		ordered_remove(&res, 0)
	}
	shrink(&res)
	return res
}

// Numbers can move in memory which the caller keeps live.
move_numbers :: proc(xs: [dynamic]int) {
	xs := xs
	if len(xs) > 0 {
		ordered_remove(&xs, 0)
	}
}
