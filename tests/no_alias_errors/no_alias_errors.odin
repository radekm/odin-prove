package no_alias_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

List :: struct {
	first: ^Node,
	count: int,
}

Holder :: struct {
	p: ^int,
}

Item :: struct {
	value: int,
	data:  ^int,
}

Callback :: struct {
	call: proc(),
}

set :: proc(#no_alias a: ^int, b: ^int) {
	a^ = 1
	b^ = 2
}

set_second :: proc(a: ^int, #no_alias b: ^int) {
	a^ = 1
	b^ = 2
}

external :: proc(#no_alias a: ^int, b: ^int) {
}

// The same memory has one owner, but two names.
set_first :: proc(#no_alias n: ^Node, list: ^List) -> int {
	n.value = 1
	if list.first == n {
		list.first.value = 2
	}
	return n.value
}

push :: proc(#no_alias n: ^Node, list: ^List) {
	n.next = list.first
	list.first = n
}

both :: proc(#no_alias a, b: ^Node) {
	a.value = 1
	b.value = 2
}

reset :: proc(#no_alias n: ^Node) {
	n.value = 0
}

reset_all :: proc(#no_alias nodes: []Node) {
	for &n in nodes {
		n.value = 0
	}
}

set_held :: proc(#no_alias xs: []int, h: Holder) {
	if len(xs) > 0 {
		xs[0] = 1
		h.p^ = 2
	}
}

set_listed :: proc(#no_alias p: ^int, others: []^int) {
	p^ = 1
	for other in others {
		if other != nil {
			other^ = 2
		}
	}
}

length :: proc(#no_alias xs: [dynamic]int, ys: []int) -> int {
	return len(xs) + len(ys)
}

lengths :: proc(#no_alias xs: [dynamic]int, ys: [dynamic]int) -> int {
	return len(xs) + len(ys)
}

fill :: proc(#no_alias xs: ^[dynamic]int, ys: ^[dynamic]int) {
	append(xs, len(ys))
}

is_same :: proc(#no_alias a: string, b: string) -> bool {
	return a == b
}

use_item :: proc(#no_alias item: ^Item) {
	item.value = 1
}

counter: int

count :: proc(#no_alias p: ^int) {
	p^ = 1
	counter = 2
}

same_variable :: proc() {
	x: int
	set(&x, &x) // ERROR: only `#no_alias a` of `set` can lead to its memory, everything else must lead to other live memory, but `&x` isn't
	_ = x
}

same_second :: proc() {
	x: int
	set_second(&x, &x) // ERROR: only `#no_alias b` of `set_second`
}

same_external :: proc() {
	x: int
	external(&x, &x) // ERROR: only `#no_alias a` of `external`
}

reordered :: proc() {
	x: int
	set(b = &x, a = &x) // ERROR: only `#no_alias a` of `set`
}

two_names :: proc() -> int {
	n: Node
	list := List{first = &n}
	return set_first(&n, &list) // ERROR: only `#no_alias n` of `set_first`
}

pushed_twice :: proc() {
	list: List
	n: Node
	push(&n, &list)
	push(&n, &list) // ERROR: `list.first` isn't proved
}

field_and_whole :: proc() {
	n: Node
	set(&n.value, &n.value) // ERROR: only `#no_alias a` of `set`
}

whole_and_field :: proc() {
	n: Node
	h := Holder{&n.value}
	use_node(&n, h) // ERROR: only `#no_alias n` of `use_node`
}

field_in_whole :: proc() {
	n: Node
	use_value(&n.value, &n) // ERROR: only `#no_alias p` of `use_value`
}

use_node :: proc(#no_alias n: ^Node, h: Holder) {
}

use_value :: proc(#no_alias p: ^int, n: ^Node) {
}

cycle :: proc() {
	n: Node
	n.next = &n
	reset(&n) // ERROR: only `#no_alias n` of `reset`
}

longer_cycle :: proc() {
	n, m: Node
	n.next, m.next = &m, &n
	reset(&n) // ERROR: only `#no_alias n` of `reset`
}

only_second :: proc() {
	n, m: Node
	n.next = &m
	both(&n, &m) // ERROR: only `#no_alias b` of `both`
}

elements :: proc() {
	nodes: [3]Node
	nodes[0].next = &nodes[1]
	reset_all(nodes[:]) // ERROR: only `#no_alias nodes` of `reset_all`
}

overlapping_parts :: proc(k: int) {
	xs: [4]int
	set_held(xs[:2], {&xs[2]})
	set_held(xs[:3], {&xs[2]}) // ERROR: only `#no_alias xs` of `set_held`
}

unknown_index :: proc(k: int) {
	xs: [4]int
	if 0 <= k && k < 4 {
		set(&xs[0], &xs[k]) // ERROR: only `#no_alias a` of `set`
	}
}

in_literal :: proc() {
	x, y: int
	set_listed(&x, {&y, nil})
	set_listed(&x, {&y, &x}) // ERROR: only `#no_alias p` of `set_listed`
}

dynamic_by_value :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	defer delete(xs)
	_ = length(xs, nil)
	_ = length(xs, xs[1:]) // ERROR: only `#no_alias xs` of `length`
}

only_capacity :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	defer delete(xs)
	ys := xs
	clear(&xs)
	_ = lengths(xs, ys) // ERROR: only `#no_alias xs` of `lengths`
}

same_header :: proc(a: Allocator) {
	xs := make([dynamic]int, a)
	fill(&xs, &xs) // ERROR: only `#no_alias xs` of `fill`
}

static_text :: proc() -> bool {
	return is_same("a", "b") // ERROR: must be owned here
}

live_param :: proc(p: ^int) {
	x: int
	set(p, &x) // ERROR: `set` has `#no_alias a`, so memory of `p` must be owned here
}

shared :: proc(n: ^Node, a: Allocator) {
	reset(n) // ERROR: must be owned here
}

global :: proc() {
	count(&counter) // ERROR: must be owned here
}

unknown_next :: proc(n: ^Node) {
	reset(n) // ERROR: but `n.next` isn't proved
}

// The promise isn't made in the called procedure, but it's broken during the call.
passed_on :: proc(#no_alias n: ^Node, list: ^List) -> int {
	n.value = 1
	change_first(n, list)
	return n.value
}

change_first :: proc(n: ^Node, list: ^List) {
	if list.first == n {
		list.first.value = 2
	}
}

use_passed_on :: proc() -> int {
	n: Node
	list := List{first = &n}
	return passed_on(&n, &list) // ERROR: only `#no_alias n` of `passed_on`
}

borrowed :: proc() {
	n: Node
	p := value_of(&n)
	use_value_of(p, &n) // ERROR: must be owned here
}

borrowed_other :: proc() {
	n: Node
	p := value_of(&n)
	reset_with(&n, p) // ERROR: only `#no_alias n` of `reset_with`
}

value_of :: proc(n: ^Node) -> ^int {
	return &n.value
}

use_value_of :: proc(#no_alias p: ^int, n: ^Node) {
}

reset_with :: proc(#no_alias n: ^Node, p: ^int) {
}

changed_in_loop :: proc() {
	x, y: int
	p := &x
	for _ in 0 ..< 2 {
		set(&y, p) // ERROR: but `p` isn't proved
		p = &y
	}
}

still_checked :: proc(n: ^Node, a: Allocator) {
	free(n, a)
	reset(n) // ERROR: must be owned here
}
