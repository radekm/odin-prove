package generic_names

import "base:runtime"
import "other"

Allocator :: runtime.Allocator

// Parameters of structures have the same name.
T :: struct {
	pointer: ^int,
}

V :: struct {
	pointer: ^int,
}

Node :: struct($K, $V: typeid) {
	key:   K,
	value: V,
	next:  ^Node(K, V),
}

Queue :: struct {
	count: int,
}

Large :: struct($T: typeid, $N: int) {
	a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q: int,
	items: [N]T,
	next:  ^Large(T, N),
}

read_large :: proc(large: ^Large(int, 3)) -> int {
	return large.next.items[2]
}

read_own :: proc(n: ^Node(int, int), q: ^Queue, r: ^other.Queue(int)) -> int {
	return n.next.value if q.count > 0 && len(r.items) > 0 else 0
}

// The export writes both types as `Node(int, string)`.
read_both :: proc(n: ^Node(int, string)) -> string {
	return n.next.value // ERROR: field of type `^Node(int, string)` isn't supported yet
}

read_other :: proc(c: ^other.Cache(int, string)) -> string {
	return c.first.value // ERROR: field of type `^Node(int, string)` isn't supported yet
}

read_unique :: proc(c: ^other.Cache(u8, string)) -> string {
	return c.first.next.value
}

read_hidden :: proc(c: ^other.Cache(u8, string)) -> string {
	if c.hidden.next.deeper.count[1] == 1 {
		return c.hidden.next.deeper.value[0]
	}
	return c.hidden.next.values[2] if c.hidden.others[0].number == 1 else ""
}

// Types with strings, the export writes them in quotes.
Named :: struct($S: string, $T: typeid) {
	value: T,
}

read_named :: proc(x: ^Named("a, b)\"(", ^int), y: ^Named("a, b)", string)) -> int {
	return x.value^ + len(y.value)
}

swap :: proc(x, y: ^$X/Node($K, $V)) {
	t := x^
	x^ = y^
	y^ = t
}

use_swap :: proc(name: string) {
	a, b: Node([]int, string)
	a.value = name
	swap(&a, &b)
}
