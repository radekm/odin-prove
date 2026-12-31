package each_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	name:      string,
	next:      ^Node,
	allocator: Allocator,
}

look :: proc(s: string) {
}

look_at_all :: proc(xs: []string) {
}

first :: proc(xs: []string) -> string {
	return xs[0] if len(xs) > 0 else ""
}

swap :: proc(xs: []string, i, j: int) {
	xs[i], xs[j] = xs[j], xs[i]
}

change :: proc(xs: []string) {
}

with_arena :: proc(xs: []string, a: Allocator) {
}

keep_in :: proc(xs: []string, a: Allocator) {
}

text_after_free :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a) // UNPROVED: the contract of `strings.split` is trusted
	delete(s, a)
	if len(parts) > 0 {
		look(parts[0]) // ERROR: `look` needs live memory in `s`
	}
}

element_after_free :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	part := parts[0] if len(parts) > 0 else ""
	delete(s, a)
	look(part) // ERROR: `look` needs live memory in `s`
}

slice_after_free :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	delete(parts, a)
	look(parts[0]) // ERROR: `parts[0]` isn't proved to be in live memory
}

freed_element :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	if len(parts) > 0 {
		delete(parts[0], a) // ERROR: which isn't proved
	}
}

freed_in_loop :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	for part, i in parts {
		if i == 1 {
			delete(s, a) // ERROR: needs `owns s from a`, which isn't proved
		}
		look(part)
	}
}

// Nothing says that the string isn't a view of the slice.
borrowed_from_slice :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	part := first(parts)
	delete(parts, a)
	look(part) // ERROR: `look` needs live memory in `s`
}

other_source :: proc(s, other: string, a: Allocator) -> []string {
	parts := strings.split(s, ",", a)
	if len(parts) > 0 {
		parts[0] = other
	}
	return parts // ERROR: `other_source` ensures `return == nil or (owns return from a and each x in return: live x from s)`
}

owned_element :: proc(s: string, a: Allocator) -> []string {
	parts := make([]string, 2, a)
	if len(parts) == 2 {
		parts[1] = strings.clone(s, a) // UNPROVED: the contract of `strings.clone` is trusted
	}
	return parts // ERROR: `owned_element` ensures
}

stored_in_loop :: proc(s, other: string, a: Allocator) {
	parts := make([]string, 5, a)
	for i in 0 ..< len(parts) { // ERROR: must hold after each iteration
		parts[i] = s if i < 3 else other
	}
}

unknown_before_loop :: proc(xs: []string, s: string) {
	for i in 0 ..< len(xs) { // ERROR: must hold before the loop
		xs[i] = s
	}
}

changed_by_call :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	if len(parts) == 0 {
		return
	}
	change(parts)
	look(parts[0]) // ERROR: `look` needs live memory in `s`
}

dead_argument :: proc(s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	if len(parts) < 2 {
		return
	}
	delete(s, a)
	swap(parts, 0, 1) // ERROR: `swap` needs live memory in `xs[_]`
}

unknown_argument :: proc(xs: []string) {
	swap(xs, 0, 1) // ERROR: `swap` needs live memory in `xs[_]`
}

bad_swap :: proc(xs: []string, other: string) {
	xs[0] = other
} // ERROR: `bad_swap` ensures `owns xs and each x in xs: live x`

reset_by_call :: proc(xs: []string, a: Allocator) {
	with_arena(xs, a) // ERROR: `with_arena` needs live memory in `xs[_]`
}

after_reset :: proc(xs: []string, a, b: Allocator) {
	free_all(a)
	if len(xs) > 0 {
		look(xs[0]) // ERROR: `look` needs live memory in `s`
	}
}

not_in_arena :: proc(xs: []string, s: string, a: Allocator) {
	xs[0] = s
	keep_in(xs, a) // ERROR: `keep_in` requires `owns xs and each x in xs: x in a`
}

moved_element :: proc(n: ^Node, a, b: Allocator) -> []^Node {
	nodes := make([]^Node, 1, b)
	if len(nodes) == 1 {
		nodes[0] = n
	}
	if n != nil {
		keep_nodes(nodes, a, b)
		free(n, a) // ERROR: needs `owns n from a`, which isn't proved
	}
	return nil
}

keep_nodes :: proc(nodes: []^Node, a, b: Allocator) {
}

other_field :: proc(nodes: []Node) {
	if len(nodes) == 0 {
		return
	}
	look(nodes[0].name)
	n := nodes[0]
	look(n.name)
	if n.next != nil {
		look(n.next.name) // ERROR: `n.next.name` isn't proved to be in live memory
	}
}

field_after_free :: proc(name: string, a: Allocator) {
	nodes := make([]Node, 1, a)
	if len(nodes) == 0 {
		return
	}
	nodes[0].name = name
	other_field(nodes)
	n := nodes[0]
	delete(name, a)
	look(n.name) // ERROR: `look` needs live memory in `s`
}

array_elements :: proc(names: ^[2]string, s: string, a: Allocator) {
	names[1] = s
} // ERROR: `array_elements` ensures `owns names and each x in names^: x in a`

store_in_element :: proc(nodes: []^Node, n: ^Node) {
	if nodes[0] != nil {
		nodes[0].next = n // ERROR: `nodes[0].next` is in memory which the caller only keeps live
	}
}

not_owned :: proc(xs: []string, a: Allocator) {
}

owned_later :: proc(xs: []string, a: Allocator) {
}

last_param :: proc(count: int, name: string, xs: []string) {
}

dead_last_param :: proc(name, s: string, a: Allocator) {
	parts := strings.split(s, ",", a)
	if len(parts) > 0 {
		delete(s, a)
		last_param(1, name, parts) // ERROR: `last_param` needs live memory in `xs[_]`
	}
}

// Only one of the slices is described.
two_slices :: proc(xs, ys: []string) -> string {
	return xs[0] // ERROR: `two_slices` ensures
}

wrong_slice :: proc(xs, ys: []string, s: string) {
	ys[0] = s
	xs[0] = ys[1]
} // ERROR: `wrong_slice` ensures

// `next` isn't mentioned by the contract, so the caller keeps it live.
by_value :: proc(nodes: [2]Node, a: Allocator) {
	if nodes[0].next != nil {
		nodes[0].next.name = "" // ERROR: is in memory which the caller only keeps live
	}
}

use_by_value :: proc(n: ^Node, a: Allocator) {
	nodes: [2]Node
	nodes[0].next = n
	free(n, a)
	by_value(nodes, a) // ERROR: `by_value` needs live memory in `nodes`
}

second_node :: proc(first, second: string, a: Allocator) {
	nodes: [2]Node
	nodes[0].name = first
	nodes[1].name = second
	delete(second, a)
	n := nodes[0]
	look(n.name) // ERROR: `look` needs live memory in `s`
}

// Other elements can still be anything.
one_stored :: proc(xs: []string, s: string) {
	xs[0] = s
} // ERROR: `one_stored` ensures
