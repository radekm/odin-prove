package variables_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

take :: proc(p: ^Node, a: Allocator) {
	free(p, a)
}

init :: proc(p: ^Node) {
	p.next = nil
}

keep :: proc(p: ^Node) {
}

two :: proc(p, q: ^Node) {
}

reset :: proc(a: Allocator) {
	free_all(a)
}

push :: proc(list: ^List, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.next = list.first
	list.first = n
}

find :: proc(list: ^List) -> ^Node {
	return list.first
}

freed :: proc(a: Allocator) {
	x: Node
	free(&x, a) // ERROR: `free(&x, a)` needs `owns &x from a`, but only `owns &x` is proved
}

freed_by_callee :: proc(a: Allocator) {
	x: Node
	take(&x, a) // ERROR: `take` requires `owns p from a`, but `owns &x from a` isn't proved, only `owns &x` is
}

returned :: proc() -> ^Node {
	x: Node
	p := &x
	return p // ERROR: `returned` ensures `owns return`, but `owns &x` isn't proved
}

returned_live :: proc(q: ^Node) -> ^Node {
	x: Node
	p := &x
	return p // ERROR: `returned_live` ensures `live return`, but
}

returned_in_field :: proc() -> Node {
	x, y: Node
	x.next = &y
	return x // ERROR: `returned_in_field` ensures `owns return.next`, but
}

used_after_block :: proc(x: int) {
	p: ^Node
	if x == 0 {
		y: Node
		p = &y
		p.value = 1
	}
	if p != nil {
		p.value = 2 // ERROR: `p.value` isn't proved to be in live memory
	}
}

used_after_return_from_loop :: proc() {
	last: ^Node
	for i := 0; i < 3; i += 1 {
		if last != nil {
			last.value = i // ERROR: `last.value` isn't proved to be in live memory
		}
		x: Node
		last = &x
	}
}

reachable_after_block :: proc(p: ^Node) {
	{
		y: Node
		p.next = &y
		p.next.value = 1
	}
	p.next.value = 2 // ERROR: `p.next.value` isn't proved to be in live memory
}

deferred_after_block :: proc() {
	p: ^Node
	defer p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
	{
		x: Node
		p = &x
	}
}

stored_in_arena :: proc(p: ^Node, a: Allocator) {
	x: Node
	p.next = &x // ERROR: `p.next` is in memory from `a`, so it can contain only pointers `in a`
}

never_returned :: proc() {
	x: Node
	keep(&x)
} // ERROR: `x` ends here, but `owns &x` isn't proved

used_while_kept :: proc() {
	x: Node
	keep(&x)
	x.value = 1 // ERROR: `x.value` isn't proved to be in live memory
}

passed_twice :: proc() {
	x: Node
	two(&x, &x) // ERROR: `two` requires `owns p and owns q`, but `owns &x` isn't proved
}

freed_without_right :: proc(p: ^Node, a: Allocator) {
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, but only `owns p` is proved
}

lost_by_reset :: proc(p: ^Node, a: Allocator) {
	free_all(a)
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

predicate_lost_by_reset :: proc(p: ^Node, a: Allocator) {
	free_all(a)
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

long_chain_lost_by_reset :: proc(p: ^Node, a: Allocator) {
	reset(a)
	if p != nil {
		p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
	}
}

// The new block can have the same address, but it's from another allocator.
wrong_allocator :: proc(p: ^Node, a, b: Allocator) {
	init(p)
	old := p
	free(p, a)
	q := make_node(b)
	if q == old {
		free(q, a) // ERROR: `free(q, a)` needs `owns q from a`, but only `owns q` is proved
	}
}

make_node :: proc(a: Allocator) -> ^Node {
	return new(Node, a)
}

replaced_in_loop :: proc(p: ^Node, a, b: Allocator) {
	p, old := p, p
	for i := 0; i < 3; i += 1 {
		if p == old {
			free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, but only `owns p` is proved
			p = new(Node, b)
			if p == nil {
				return
			}
		}
	}
}

borrowed_from_changed :: proc(a: Allocator) {
	list: List
	push(&list, a)
	found := find(&list)
	list.first = nil
	if found != nil {
		found.value = 1 // ERROR: `found.value` isn't proved to be in live memory
	}
}

borrowed_from_changed_by_call :: proc(a: Allocator) {
	list: List
	push(&list, a)
	found := find(&list)
	push(&list, a)
	if found != nil {
		found.value = 1 // ERROR: `found.value` isn't proved to be in live memory
	}
}

changed_in_loop :: proc(a: Allocator) {
	x, y: Node
	p := &x
	p.next = &y
	for i := 0; i < 3; i += 1 {
		p.next.value = 1 // ERROR: `p.next.value` isn't proved to be in live memory
		n := new(Node, a)
		x.next = n
		if n == nil {
			return
		}
		free(n, a)
	}
}

borrowed_and_changed_in_loop :: proc(a: Allocator) {
	list: List
	push(&list, a)
	found := find(&list)
	for i := 0; i < 3; i += 1 {
		if found != nil {
			found.value = i // ERROR: `found.value` isn't proved to be in live memory
		}
		list.first = nil
	}
}

kept_in_loop :: proc() {
	x: Node
	for i := 0; i < 3; i += 1 { // ERROR: `owns &x` must hold after each iteration, because it holds before the loop
		if i == 1 {
			keep(&x)
		}
	}
}

owned_by_invariant :: proc() {
	x: Node
	p := &x
	for i := 0; i < 3; i += 1 {
		x.value = 1
		keep(p)
		x.value = 2 // ERROR: `x.value` isn't proved to be in live memory
	}
}

changed_slice :: proc(xs, ys: []string, a: Allocator) {
	xs := xs
	p := &xs
	for x in xs { // ERROR: `xs` may be changed in the loop
		_ = x
		p^ = ys
	}
}

number_changed_through_pointer :: proc(p: ^Node, a: Allocator) {
	x := 1
	q := &x
	free(p, a)
	q^ = 2
	if x == 2 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	}
}

used_after_break :: proc() {
	p: ^Node
	for {
		x: Node
		p = &x
		break
	}
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

deferred_after_return :: proc() {
	p: ^Node
	defer if p != nil {
		p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
	}
	{
		x: Node
		p = &x
		return
	}
}

number_changed_in_loop :: proc(p: ^Node, a: Allocator) {
	x := 0
	q := &x
	for i := 0; i < 3; i += 1 {
		if x == 1 {
			free(p, a)
			free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
			return
		}
		q^ = 1
	}
}

result_in_memory :: proc(p: ^Node, a: Allocator) -> (result: ^Node) {
	q := &result
	defer if q^ != nil {
		free(p, a)
	}
	return p // ERROR: `result_in_memory` ensures `return == nil or owns return from a`, but
}

// In the following procedures the second node can have the same address as the first one, but it's from `b`.
single_node :: proc(a: Allocator) -> ^Node {
	n := new(Node, a)
	for n == nil {
	}
	return n
}

freed_and_replaced :: proc(p: ^Node, a, b: Allocator) {
	init(p)
	free(p, a)
	q := single_node(b)
	if q == p {
		free(q, a) // ERROR: `free(q, a)` needs `owns q from a`, but only `owns q` is proved
	}
}

reset_and_replaced :: proc(p: ^Node, a, b: Allocator) {
	keep(p)
	free_all(a)
	q := single_node(b)
	if q == p {
		free(q, a) // ERROR: `free(q, a)` needs `owns q from a`, but only `owns q` is proved
	}
}

replaced_in_previous_iteration :: proc(p: ^Node, a, b: Allocator) {
	n := p
	for i := 0; i < 3; i += 1 {
		if n == p {
			free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, but only `owns n` is proved
			n = single_node(b)
		}
	}
}

advance :: proc(x: ^int) -> bool {
	x^ += 1
	return x^ < 3
}

changed_by_condition :: proc(p: ^Node, a: Allocator) {
	x := 0
	for advance(&x) {
	}
	if x != 0 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

changed_in_condition :: proc(p: ^Node) -> ^Node {
	x := 0
	for i := 0; i < 3 || advance(&x); i += 1 {
		if i < 3 && x == 2 { // `advance` was called only in previous iterations
			return p // ERROR: `changed_in_condition` ensures `return == nil`, but `return == nil` isn't proved
		}
	}
	return nil
}

list_is_empty :: proc(list: ^List, a: Allocator) -> bool {
	list.first = nil
	return false
}

pointer_changed_by_condition :: proc(p: ^Node, a: Allocator) {
	list: List
	list.first = p
	for list_is_empty(&list, a) {
	}
	free(list.first, a) // ERROR: `free(list.first, a)` needs `owns list.first from a`
}
