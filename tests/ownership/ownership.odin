package ownership

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
	inner: Inner,
}
Inner :: struct {
	other: ^Node,
	ratio: f32,
}

either :: proc(p, q, r: ^Node, a: Allocator) {
	r.value = 1
	free(r, a)
}

bad_either :: proc(p, q, r: ^Node, a: Allocator) {
	r.value = 1
	free(r, a)
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

short_circuit :: proc(p: ^Node, a: Allocator, flag: bool) {
	if flag && p.value > 1 || !flag && p.inner.other == nil {
		free(p, a)
		return
	}
	p.value += 1
	free(p, a)
}

bad_condition :: proc(p: ^Node, a: Allocator, x, y: int) {
	if x < y {
		free(p, a)
	}
	if x <= y {
		p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
	}
}

good_condition :: proc(p: ^Node, a: Allocator, x, y: int) {
	if x < y {
		free(p, a)
	}
	if !(y > x) {
		p.value = 1
	}
}

bad_not_a_number :: proc(p: ^Node, a: Allocator) {
	if p.inner.ratio != p.inner.ratio {
		free(p, a)
	}
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

bad_overflow :: proc(p: ^Node, a: Allocator, x: int) {
	if x + 1 < x {
		free(p, a)
	}
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

swap_in_structure :: proc(p, q: ^Node, a: Allocator) {
	p.inner.other, q.inner.other = q, p
	inner := p.inner
	free(inner.other, a)
	free(p, a)
}

destroy :: proc(p: ^Node, a: Allocator) -> ^Node {
	free(p, a)
	return nil
}

bad_store_after_call :: proc(p: ^Node, a: Allocator) {
	p.next = destroy(p, a) // ERROR: `p.next` isn't proved to be in live memory
}

bad_argument_order :: proc(p: ^Node, a: Allocator) {
	consume_two(a = a, second = destroy(p, a), value = p.value) // ERROR: `p.value` isn't proved to be in live memory
}

good_argument_order :: proc(p: ^Node, a: Allocator) {
	consume_two(value = p.value, a = a, second = destroy(p, a))
}

consume_two :: proc(second: ^Node, value: int, a: Allocator) {
}

nested_loops :: proc(first: ^Node, a: Allocator, count: int) -> (rest: ^Node) {
	rest = first
	outer: for i := 0; i < count; i += 1 {
		for {
			if rest == nil {
				break outer
			}
			if rest.value == i {
				continue outer
			}
			next := rest.next
			free(rest, a)
			rest = next
			if i == 3 {
				return
			}
		}
	}
	return
}

bad_break :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		if n.value == 1 {
			free(n, a)
			break
		}
		n = n.next // memory which is never freed isn't an error
	}
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
}

memory_around_loop :: proc(p: ^Node, a: Allocator) {
	p.value = 0
	for i := 0; i < 3; i += 1 {
	}
	p.value = 1
	free(p, a)
}

bad_changed_in_loop :: proc(p, q: ^Node, a: Allocator) {
	n := p
	for i := 0; i < 3; i += 1 {
		n = q
	}
	free(p, a)
	n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
}

unfold_pair :: proc(p, q: ^Node, a: Allocator) {
	q.value = 1
	free(p, a)
	free(q, a)
}

reversed :: proc(p: ^Node, a: Allocator) {
	unfold_pair(p, p.next, a)
}

two_shapes :: proc(first: ^Node, a: Allocator) {
	other_shape(first, a) // ERROR: `other_shape` requires `chain(first, a)`
}

other_shape :: proc(first: ^Node, a: Allocator) {
}

pointer_to_number :: proc(x: ^int, a: Allocator) {
	x^ = 5
	if x^ != 5 {
		x^ = 1
		free(x, a)
		free(x, a)
	}
	if x^ == 5 {
		free(x, a)
	}
	x^ += 1 // ERROR: `x^` isn't proved to be in live memory
}

failed_allocation :: proc(a: Allocator) -> (n: ^Node, err: runtime.Allocator_Error) {
	n, err = new(Node, a)
	if err != nil {
		return nil, err
	}
	m := new(Node, a)
	if m == nil {
		free(n, a)
		return nil, err
	}
	return
}

return_pair :: proc(a: Allocator) -> (first, second: ^Node) {
	first = new(Node, a)
	return first, new(Node, a)
}

use_pair :: proc(a: Allocator) {
	x, y := return_pair(a)
	free(y, a)
	free(x, a)
	free(y, a) // ERROR: `free(y, a)` needs `owns y from a`
}

bad_unowned_result :: proc(p: ^Node, a: Allocator) {
	n := p.next
	n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
}

bad_comparison :: proc(p: ^Node, a: Allocator) {
	p.next = p
} // ERROR: `bad_comparison` ensures `owns p from a and p.next == nil`, but `p.next == nil` isn't proved

unreadable :: proc(p: ^Node, a: Allocator) {
}

not_supported_yet :: proc(p: ^Node) { // UNPROVED: `not_supported_yet` isn't verified, pointer `p`
	p.value = 1
}

always_nil :: proc(p: ^Node, a: Allocator) {
	r: ^Node
	r.next = r.next // ERROR: `r.next` always accesses memory through `nil`
	free(p, a)
	free(p, a)
}

nil_in_branch :: proc(p: ^Node, a: Allocator) {
	if p == nil {
		p.value = 1 // ERROR: `p.value` always accesses memory through `nil`
	}
}

nil_on_some_paths :: proc(a: Allocator, flag: bool) {
	n: ^Node
	if flag {
		n = new(Node, a)
	}
	n.value = 1
	free(n, a)
}

recursive :: proc(p: ^Node, a: Allocator) {
	if p == nil {
		return
	}
	recursive(p.next, a)
	free(p, a)
}

unusable_allocator :: proc() {
	a: Allocator
	_ = new(Node, a) // UNPROVED: allocator `a`, which isn't a parameter
}
