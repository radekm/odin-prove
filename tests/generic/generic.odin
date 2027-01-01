package generic

import "base:runtime"

Allocator :: runtime.Allocator

Item :: struct {
	name:  string,
	count: int,
}

Color :: enum {
	Red,
	Green,
}

store :: proc(x: $T, a: Allocator) -> ^T {
	p := new(T, a)
	if p != nil {
		p^ = x
	}
	return p
}

use_store :: proc(name: string, a: Allocator) {
	number := store(1, a)
	other := store(2, a)
	text := store(name, a)
	color := store(Color.Green, a)
	_, _, _, _ = number, other, text, color
}

// `T` is a pointer or a slice.
release :: proc(x: $T, a: Allocator) {
	when size_of(T) == size_of(rawptr) {
		free(x, a)
	} else {
		delete(x, a)
	}
}

use_release :: proc(a: Allocator) {
	if item := new(Item, a); item != nil {
		release(item, a)
	}
	release(make([]int, 3, a), a)
}

swap :: proc(x, y: ^$T) {
	old := x^
	x^ = y^
	y^ = old
}

use_swap :: proc(items: []Item) {
	i, j := 1, 2
	swap(&i, &j)
	c, d := Color.Red, Color.Green
	swap(&c, &d)
}

last :: proc(xs: $S/[]$E) -> (res: E) {
	r := xs[len(xs) - 1]
	return r
}

use_last :: proc(names: []string) -> string {
	n := last([]int{1, 2})
	if n == 2 {
		return last(names)
	}
	return ""
}

// Calls itself with the same types.
depth :: proc(x: $T, left: int) -> int {
	if left == 0 {
		return 0
	}
	return depth(x, left - 1) + 1
}

// A generic procedure which calls another one.
store_twice :: proc(x: $T, a: Allocator) -> (p, q: ^T) {
	p = store(x, a)
	q = store(x, a)
	n := depth(x, 2)
	_ = n
	return
}

use_store_twice :: proc(a: Allocator) {
	p, q := store_twice(u8(1), a)
	r, s := store_twice("x", a)
	_, _, _, _ = p, q, r, s
}

first_of :: proc(xs: [$N]$T, $M: int) -> T {
	#assert(M < N)
	ys := [N]T{}
	ys = xs
	return ys[M]
}

make_it :: proc($T: typeid, $N: int, a: Allocator) -> []T {
	return make([]T, N, a)
}

use_constants :: proc(a: Allocator) {
	x := first_of([2]string{"a", "b"}, 1)
	y := first_of([3]int{1, 2, 3}, 0)
	_, _ = x, y
	items := make_it(Item, 4, a)
	bytes := make_it(u8, 2, a)
	delete(items, a)
	delete(bytes, a)
}

// The group chooses one of them.
size_of_value :: proc(x: ^$T, scale: int) -> int {
	return size_of_slice([]T{}, scale)
}

size_of_slice :: proc(xs: []$T, scale: int) -> int {
	return len(xs) * scale
}

size :: proc {
	size_of_value,
	size_of_slice,
}

use_group :: proc() -> int {
	x := true
	return size(&x, scale = 2) + size([]int{1}, 3)
}

// Nested procedures exist for each use of the outer one. Loops in unused branches of `when` are counted too.
outer :: proc(xs: []$T, a: Allocator) {
	inner :: proc(x: T, a: Allocator) -> ^T {
		return store(x, a)
	}
	generic_inner :: proc(x: $U, y: T) -> U {
		return x
	}
	when size_of(T) == 8 {
		for x in xs {
			_ = generic_inner(x, x)
		}
	} else when size_of(T) == 16 {
		count := 0
		for x in xs {
			_ = generic_inner(len(xs), x)
			count += 1
		}
	}
	p: ^T
	for x in xs {
		p = inner(x, a)
	}
	_ = p
}

use_outer :: proc(names: []string, numbers: []int, others: []i32, a: Allocator) {
	outer(numbers, a)
	outer(others, a)
	outer(names, a)
}

never_called :: proc(x: $T) -> T {
	nested :: proc(x: T) -> T {return x}
	return nested(x)
}

// Not a generic one.
in_when :: proc(p: ^Item, a: Allocator) {
	when size_of(Item) == 24 {
		q := p
		switch q.count {
		case 1:
			when size_of(int) == 1 {
				free(q, a)
				free(q, a)
			}
		}
		defer free(q, a)
	} else {
		free(p, a)
		free(p, a)
	}
	q.count = 1
}
