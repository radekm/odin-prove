package generic_structures

import "base:runtime"
import "core:container/lru"
import "core:container/queue"

Allocator :: runtime.Allocator

Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

List :: struct($T: typeid) {
	first: ^Node(T),
	count: int,
}

Item :: struct {
	name:  string,
	count: int,
}

Pair :: struct {
	x, y: int,
}

Numbers :: List(int)
Other_Numbers :: distinct List(int)

push :: proc(list: ^List($T), value: T, a: Allocator) -> bool {
	n := new(Node(T), a)
	if n == nil {
		return false
	}
	n^ = Node(T){value, list.first}
	list.first = n
	list.count += 1
	return true
}

pop :: proc(list: ^$L/List($T), a: Allocator) -> (value: T, ok: bool) {
	n := list.first
	if n == nil {
		return
	}
	value = n.value
	list.first = n.next
	list.count -= 1
	free(n, a)
	return value, true
}

destroy :: proc(list: ^List($T), a: Allocator) {
	for n := list.first; n != nil; {
		next := n.next
		free(n, a)
		n = next
	}
	list^ = {}
}

last :: proc(list: ^List($T)) -> ^T {
	res: ^T
	for n := list.first; n != nil; n = n.next {
		res = &n.value
	}
	return res
}

use_numbers :: proc(a: Allocator) -> int {
	list: Numbers
	defer destroy(&list, a)
	push(&list, 1, a)
	push(&list, 2, a)
	if p := last(&list); p != nil {
		p^ += 1
	}
	x, ok := pop(&list, a)
	other: Other_Numbers
	defer destroy(&other, a)
	push(&other, 3, a)
	y, other_ok := pop(&other, a)
	return x + y if ok && other_ok else 0
}

use_others :: proc(name: string, a: Allocator) -> string {
	names := List(string){}
	defer destroy(&names, a)
	push(&names, name, a)
	pairs: List(Pair)
	defer destroy(&pairs, a)
	push(&pairs, Pair{x = 1}, a)
	slices: List([]^Item)
	defer destroy(&slices, a)
	push(&slices, nil, a)
	s, _ := pop(&slices, a)
	_ = s
	res, _ := pop(&names, a)
	return res
}

// Not generic procedures.
sum :: proc(list: ^Numbers) -> int {
	res := 0
	for n := list.first; n != nil; n = n.next {
		res += n.value
	}
	return res
}

clear :: proc(list: ^List(int), a: Allocator) {
	destroy(list, a)
}

make_node :: proc(a: Allocator) -> ^Node(int) {
	n := new(Node(int), a)
	if n != nil {
		n.value = 1
	}
	return n
}

make_list :: proc(a: Allocator) -> ^Numbers {
	return new(Numbers, a)
}

// Nodes which own their values too.
destroy_slices :: proc(list: ^List([]$E), a: Allocator) {
	for n := list.first; n != nil; {
		next := n.next
		delete(n.value, a)
		free(n, a)
		n = next
	}
	list^ = {}
}

use_slices :: proc(a: Allocator) {
	numbers: List([]int)
	names: List([]string)
	if n := new(Node([]int), a); n != nil {
		n.value = make([]int, 3, a)
		numbers.first = n
	}
	if n := new(Node([]string), a); n != nil {
		n.value = make([]string, 2, a)
		names.first = n
	}
	destroy_slices(&numbers, a)
	destroy_slices(&names, a)
}

// Constants.
Ring :: struct($N: int, $T: typeid) where N > 0 {
	items: [N]^T,
	used:  int,
}

Mode :: enum {
	Slow,
	Fast,
}

Options :: struct($T: typeid, $M: Mode = Mode.Fast) {
	value: ^T,
}

init :: proc(ring: ^Ring($N, $T), a: Allocator) {
	for i in 0 ..< N {
		ring.items[i] = new(T, a)
	}
}

free_items :: proc(ring: ^Ring($N, $T), a: Allocator) {
	for i in 0 ..< N {
		free(ring.items[i], a)
	}
	ring^ = {}
}

capacity :: proc(ring: Ring($N, $T)) -> int {
	return N
}

use_rings :: proc(a: Allocator) -> int {
	numbers: Ring(2, int)
	init(&numbers, a)
	free_items(&numbers, a)
	names: Ring(3, string)
	init(&names, a)
	free_items(&names, a)
	return capacity(Ring(2, int){}) + capacity(Ring(4, string){})
}

read_options :: proc(options: Options(int)) -> int {
	slow := Options(int, .Slow){value = options.value}
	p := new(Options(int, .Slow))
	if p != nil {
		p^ = {}
		free(p)
	}
	return slow.value^
}

// Structures with many fields and types from other packages, which this one doesn't name.
Large :: struct($T: typeid) {
	a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q: int,
	value: T,
	next:  ^Large(T),
}

read_others :: proc(large: ^Large(string), cache: ^lru.Cache(int, string), numbers: ^queue.Queue(int)) -> string {
	if cache.head != nil && cache.head.next != nil && numbers.len > 0 {
		return cache.head.next.value
	}
	return large.next.value
}

// A predicate about values of any type.
Number :: int

store_both :: proc(list: ^List($T), xs: [2]T, a: Allocator) {
	for x in xs {
		n := new(Node(T), a)
		if n == nil {
			return
		}
		n.value, n.next = x, list.first
		list.first = n
	}
}

use_store_both :: proc(name: string, a: Allocator) {
	numbers: List(Number)
	store_both(&numbers, {1, 2}, a)
	clear_numbers(&numbers, a)
	names: List(string)
	store_both(&names, {name, "x"}, a)
	pairs: List(Pair)
	store_both(&pairs, {}, a)
}

clear_numbers :: proc(list: ^List(Number), a: Allocator) {
	for list.first != nil {
		n := list.first
		list.first = n.next
		free(n, a)
	}
}
