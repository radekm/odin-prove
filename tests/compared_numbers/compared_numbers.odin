package compared_numbers

import "base:runtime"

Allocator :: runtime.Allocator

CAPACITY :: 8
SMALLEST :: -3

Stack :: struct {
	data: [CAPACITY]int,
	len:  int,
}

Ring :: struct($N: int, $T: typeid) {
	data: [N]T,
	len:  int,
}

Node :: struct {
	value: int,
	next:  ^Node,
}

push :: proc(s: ^Stack, x: int) -> bool {
	if s.len < CAPACITY {
		s.data[s.len] = x
		s.len += 1
		return true
	}
	return false
}

use_push :: proc() -> int {
	s: Stack
	for i in 0 ..< 20 {
		push(&s, i)
	}
	return s.len
}

// The position is either -1 or valid.
find :: proc(xs: []int, x: int) -> int {
	for y, i in xs {
		if x == y {
			return i
		}
	}
	return -1
}

find_or_free :: proc(xs: []int, n: ^Node, a: Allocator) {
	i := find(xs, 1)
	if i >= 0 && i >= len(xs) {
		n.value = 1
		free(n, a)
	}
	if i < -1 {
		free(n, a)
	}
	free(n, a)
}

count_down :: proc(n: int) -> int {
	i := n
	for i > 0 {
		i -= 1
	}
	return i
}

ring_push :: proc(r: ^Ring($N, $T), x: T) -> bool {
	if r.len >= N {
		return false
	}
	r.data[r.len] = x
	r.len += 1
	return true
}

use_ring :: proc(name: string) {
	a: Ring(3, int)
	b: Ring(4, string)
	ring_push(&a, 1)
	ring_push(&a, 2)
	ring_push(&b, name)
	ring_clear(&a)
	ring_push(&a, 3)
}

ring_clear :: proc(r: ^Ring($N, $T)) {
	r.len = 0
}

local_constant :: proc(n: int) -> int {
	i := 0
	for i < n {
		i = min(i + 1, CAPACITY)
		if i == CAPACITY {
			break
		}
	}
	CAPACITY :: 2
	return i
}

positive :: proc(n: ^Node, a: Allocator) -> int {
	value := n.value
	free(n, a)
	return value
}

unsigned :: proc(x: uint, small: u8) -> uint {
	return x
}

lengths :: proc(text: string, xs: [dynamic]int, ys: [4]int) -> int {
	return len(text)
}

sum :: proc(nodes: []^Node, limit: int) -> int {
	total := 0
	for n in nodes {
		total = max(total, n.value)
	}
	return total
}
