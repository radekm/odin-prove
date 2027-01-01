package slices_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
	name:  string,
}

Empty :: struct {}

sum :: proc(xs: []int) -> (total: int) {
	for x in xs {
		total += x
	}
	return
}

look :: proc(names: []string) {
}

look_at_node :: proc(n: ^Node) {
}

take_node :: proc(n: ^Node) {
}

keep_part :: proc(xs: []int, a: Allocator) {
}

after_delete :: proc(a: Allocator) {
	xs := make([]int, 3, a)
	delete(xs, a)
	xs[0] = 1 // ERROR: `xs[0]` isn't proved to be in live memory
}

part_after_delete :: proc(xs: []int, a: Allocator) {
	part := xs[1:]
	delete(xs, a)
	_ = part[0] // ERROR: `part[0]` isn't proved to be in live memory
}

prefix_after_delete :: proc(xs: []int, a: Allocator) {
	part := xs[:1]
	delete(xs, a)
	_ = sum(part) // ERROR: `sum` needs live memory in `xs` and everything reachable from it, but `part` isn't proved
}

element_after_delete :: proc(xs: []int, a: Allocator) {
	x := &xs[0]
	delete(xs, a)
	x^ = 1 // ERROR: `x^` isn't proved to be in live memory
}

iterated_part_after_delete :: proc(xs: []int, a: Allocator) {
	part := xs[1:]
	delete(xs, a)
	for x in part { // ERROR: elements of `part` aren't proved to be in live memory
	}
}

delete_twice :: proc(s: string, a: Allocator) {
	delete(s, a)
	delete(s, a) // ERROR: `delete(s, a)` needs `owns s from a`, which isn't proved
}

delete_part :: proc(xs: []int, a: Allocator) {
	if len(xs) > 2 {
		delete(xs[1:], a) // ERROR: `delete(xs[1:], a)` needs `owns xs[1:] from a`, which isn't proved
	}
}

delete_prefix :: proc(xs: []int, a: Allocator) {
	delete(xs[:1], a) // ERROR: `delete(xs[:1], a)` needs `owns xs[:1] from a`, which isn't proved
}

// The pointer isn't `nil`, so it would free the whole block.
delete_empty_part :: proc(xs: []int, a: Allocator) {
	part := xs[:0]
	delete(part, a) // ERROR: `delete(part, a)` needs `owns part from a`, which isn't proved
	delete(xs, a)
}

delete_empty_string :: proc(s: string, a: Allocator) {
	if s == "" {
		delete(s, a) // ERROR: `delete(s, a)` needs `owns s from a`, which isn't proved
	}
}

failed_make :: proc(n: ^int, a: Allocator) {
	xs := make([]int, 3, a)
	if xs == nil {
		free(n, a)
	}
	n^ = 1 // ERROR: `n^` isn't proved to be in live memory
}

delete_with_wrong_allocator :: proc(xs: []int, a, b: Allocator) {
	delete(xs, b) // ERROR: `delete(xs, b)` needs `owns xs from b`, but only `owns xs from a` is proved
}

delete_literal :: proc(a: Allocator) {
	delete("x", a) // ERROR: needs `owns
}

free_element :: proc(xs: []int, a: Allocator) {
	free(&xs[0], a) // ERROR: `free(&xs[0], a)` needs `owns &xs[0] from a`, which isn't proved
}

own_part :: proc(xs: []int, a: Allocator) {
	keep_part(xs[1:], a) // ERROR: `keep_part` requires `owns xs from a`, but `owns xs[1:] from a` isn't proved
}

own_element :: proc(nodes: []Node, a: Allocator) {
	take_node(&nodes[0])
	delete(nodes, a) // ERROR: `delete(nodes, a)` needs `owns nodes from a`, which isn't proved
}

// Facts about an empty part say nothing about the slice.
empty_part_in_loop :: proc(xs: []int, a, b: Allocator) {
	part := xs[:0]
	for i := 0; i < 3; i += 1 {
		free_all(a)
	}
	xs[0] = 1 // ERROR: `xs[0]` isn't proved to be in live memory
}

empty_part_after_call :: proc(xs: []int, a, b: Allocator) {
	part := xs[:0]
	keep_in(part, b)
	free_all(a)
	xs[0] = 1 // ERROR: `xs[0]` isn't proved to be in live memory
}

keep_in :: proc(xs: []int, a: Allocator) {
}

always_outside :: proc(a: Allocator) {
	xs := make([]int, 3, a)
	if xs != nil {
		xs[3] = 1 // ERROR: `xs[3]` is always out of bounds
	}
}

always_outside_part :: proc(xs: []int) {
	if len(xs) == 2 {
		_ = xs[1:3] // ERROR: `xs[1:3]` is always out of bounds
	}
}

// `i` is truncated before it's checked.
large_index :: proc(xs: []int, i: i128, n: ^int, a: Allocator) {
	_ = xs[i]
	if len(xs) == 1 && i != 0 {
		free(n, a)
	}
	n^ = 1 // ERROR: `n^` isn't proved to be in live memory
}

// Such a slice can be `nil` and still have elements.
elements_without_size :: proc(xs: []Empty, n: ^int, a: Allocator) {
	if xs == nil && len(xs) > 0 {
		free(n, a)
	}
	n^ = 1 // ERROR: `n^` isn't proved to be in live memory
}

always_outside_empty :: proc(a: Allocator) {
	xs := make([]int, 0, a)
	_ = xs[0] // ERROR: `xs[0]` is always out of bounds
}

store_dead_element :: proc(names: []string, s: string, a, b: Allocator) {
	names[0] = s // ERROR: `names[0]` is in memory from `a`, so it can contain only pointers `in a`, but `s in a` isn't proved
}

store_through_element :: proc(nodes: []Node, n: ^Node, a: Allocator) {
	first := &nodes[0]
	first.next = n // ERROR: `first.next` is in memory from `a`, so it can contain only pointers `in a`
}

store_to_live :: proc(names: []string, s: string) {
	names[0] = s // ERROR: `names[0]` is in memory which the caller only keeps live
}

store_to_live_part :: proc(names: []string, s: string) {
	part := names[1:]
	part[0] = s // ERROR: `part[0]` is in memory which the caller only keeps live
}

element_of :: proc(nodes: []Node) -> ^Node {
	return &nodes[1]
}

part_of :: proc(nodes: []Node) -> []Node {
	return nodes[1:]
}

borrowed_element_after_delete :: proc(a: Allocator) {
	nodes := make([]Node, 2, a)
	n := element_of(nodes)
	delete(nodes, a)
	n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
}

borrowed_part_after_store :: proc(a: Allocator) {
	nodes := make([]Node, 2, a)
	n := element_of(nodes)
	other := new(Node, a)
	nodes[1].next = other
	if n.next != nil { // ERROR: `n.next` isn't proved to be in live memory
	}
}

borrowed_part_after_store_through_element :: proc(a: Allocator) {
	nodes := make([]Node, 2, a)
	part := part_of(nodes)
	first := &nodes[1]
	first.next = new(Node, a)
	_ = part[0] // ERROR: `part[0]` isn't proved to be in live memory
}

// Elements are the freed ones.
pass_freed_element :: proc(a: Allocator) {
	names := make([]string, 2, a)
	name := strings.clone("x", a) // UNPROVED: the contract of `strings.clone` is trusted
	if names == nil {
		return
	}
	names[0] = name
	delete(name, a)
	look(names) // ERROR: `look` needs live memory in `names` and everything reachable from it, but `name` isn't proved
}

pass_freed_field :: proc(a: Allocator) {
	nodes := make([]Node, 2, a)
	n := new(Node, a)
	if nodes == nil || n == nil {
		return
	}
	nodes[0].next = n
	free(n, a)
	look_at_node(&nodes[1]) // ERROR: `look_at_node` needs live memory in `n` and everything reachable from it
}

pass_unknown_elements :: proc(names: []string, a: Allocator) {
	look(names[1:]) // ERROR: but `names[_]` isn't proved to be in live memory
}

move_unknown_elements :: proc(names: []string, a: Allocator) -> []string {
	return names // ERROR: `names in a` needs the same for all its pointers, but `names[_] in a` isn't proved
}

stored_through_field :: proc(a: Allocator) {
	nodes := make([]Node, 2, a)
	if nodes == nil {
		return
	}
	link := &nodes[0].next
	link^ = &nodes[1]
	look_at_node(&nodes[1])
}

read_owned_element :: proc(a: Allocator) {
	nodes := make([]^Node, 2, a)
	n := new(Node, a)
	if nodes == nil || n == nil {
		return
	}
	nodes[0] = n
	nodes[0].value = 1 // ERROR: `nodes[0].value` isn't proved to be in live memory
}

element_from_other_arena :: proc(a, b: Allocator) -> []string {
	names := make([]string, 2, a)
	if names == nil {
		return nil
	}
	names[0] = strings.clone("x", b)
	return names // ERROR: `names in a` needs the same for all its pointers
}

part_from_other_arena :: proc(a, b: Allocator) -> []int {
	xs := make([]int, 2, b)
	if xs == nil {
		return nil
	}
	return xs[1:] // ERROR: but `xs in a` isn't proved, only `owns xs from b` is
}

moved_with_part :: proc(a: Allocator) -> []int {
	xs := make([]int, 2, a)
	if xs == nil {
		return nil
	}
	part := xs[1:]
	defer delete(xs, a) // ERROR: `delete(xs, a)` needs `owns xs from a`, which isn't proved
	keep_in(part, a) // the whole slice was moved
	return nil
}

not_empty_result :: proc(xs: []int) -> []int {
	return xs[:0] // ERROR: `not_empty_result` ensures `return == nil`, but `return == nil` isn't proved
}

not_nil_string :: proc(s: string) -> string {
	if s == "" {
		return s // ERROR: `not_nil_string` ensures `return == nil`, but `return == nil` isn't proved
	}
	return ""
}

unknown_contents_in_loop :: proc(names: []string, a: Allocator) {
	for i := 0; i < len(names); i += 1 {
		if len(names[i]) > 0 {
			_ = names[i][0] // ERROR: `names[i][0]` isn't proved to be in live memory
		}
	}
}

changed_part :: proc(xs: []int, a: Allocator) {
	rest := xs[1:]
	for len(rest) > 0 {
		rest[0] = 1 // ERROR: `rest[0]` isn't proved to be in live memory
		rest = rest[1:]
	}
}

compare_after_delete :: proc(s, other: string, a: Allocator) -> bool {
	if len(other) == 0 && s == other {
		return true
	}
	delete(s, a)
	return "x" < s // ERROR: `s` isn't proved to be in live memory
}

switch_after_delete :: proc(s: string, a: Allocator) {
	delete(s, a)
	switch s { // ERROR: `s` isn't proved to be in live memory
	case "":
	case "x":
	}
}

switch_range_after_delete :: proc(s: string, a: Allocator) {
	delete(s, a)
	switch "x" {
	case "a" ..= s: // ERROR: `s` isn't proved to be in live memory
	}
}

switch_from_deleted :: proc(s: string, a: Allocator) {
	delete(s, a)
	switch "x" {
	case s ..= "z": // ERROR: `s` isn't proved to be in live memory
	}
}

// The slice can be `nil` even here.
loop_without_size :: proc(xs: []Empty, n: ^int, a: Allocator) {
	for _ in xs {
		if xs == nil {
			free(n, a)
		}
		n^ = 1 // ERROR: `n^` isn't proved to be in live memory
		break
	}
}

// The compiler reads slices again after it evaluates their indices.
replace :: proc(xs: ^[]int, other: []int) -> int {
	xs^ = other
	return 0
}

part_replaced_by_index :: proc(xs, other: []int, a: Allocator) -> int {
	xs := xs
	part := xs[replace(&xs, other):] // ERROR: `xs` may be changed by the call in its index
	delete(other, a)
	return part[0]
}

length_replaced_by_index :: proc(xs, other: []int) -> int {
	xs := xs
	return xs[:][min(replace(&xs, other), 5)] // ERROR: `xs` may be changed by the call in its index
}

freed_by_index :: proc(table: ^Table, a: Allocator) -> int {
	return table.sizes[1:free_table(table, a)][0] // ERROR: `table.sizes` isn't proved to be in live memory
}

free_table :: proc(table: ^Table, a: Allocator) -> int {
	free(table, a)
	return 1
}

Table :: struct {
	sizes: []int,
}

index_in_arena :: proc(table: ^Table, a: Allocator) -> int {
	return table.sizes[sum(table.sizes)] // ERROR: `table.sizes` may be changed by the call in its index
}

global_sizes: []int

changed_global_index :: proc() -> int {
	global_sizes = nil
	return global_sizes[sum({1})] // ERROR: `global_sizes` may be changed by the call in its index
}

// `xs[:]` isn't a copy.
changed_whole_part :: proc(xs, other: []int) -> (total: int) {
	xs := xs
	for x in xs[:] { // ERROR: `xs[:]` may be changed in the loop
		total += x
		xs = other
	}
	return
}

changed_part_from_zero :: proc(xs, other: []int) -> (total: int) {
	ZERO :: 1 - 1
	xs := xs
	for x in (xs[ZERO:])[0:] { // ERROR: `(xs[ZERO:])[0:]` may be changed in the loop
		total += x
		xs = other
	}
	return
}
