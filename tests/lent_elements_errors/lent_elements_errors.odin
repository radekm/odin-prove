package lent_elements_errors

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

Table :: struct {
	lists: [4]List,
	count: int,
}

take :: proc(list: ^List) {
}

keep :: proc(list: ^List) {
	list.first = nil
}

two :: proc(a, b: ^List) {
}

take_part :: proc(lists: []List) {
}

keep_part :: proc(lists: []List) {
}

two_parts :: proc(a, b: []List) {
}

with_lists :: proc(list: ^List, lists: []List) {
}

with_part :: proc(part, lists: []List) {
}

count_of :: proc(lists: []List) -> int {
	return lists[0].count
}

find :: proc(list: ^List) -> ^Node {
	return list.first
}

first_list :: proc(lists: []List) -> ^List {
	return &lists[0]
}

set_count :: proc(list: ^List) {
	list.count = 1
}

clear_list :: proc(list: ^List) {
	list.first = nil
}

passed_twice :: proc(lists: []List) {
	two(&lists[0], &lists[1])
	two(&lists[1], &lists[1]) // ERROR: `two` requires `owns a and owns b`, but `owns &lists[1]` isn't proved
}

maybe_passed_twice :: proc(lists: []List, i, j: int) {
	if i != j {
		two(&lists[i], &lists[j])
	}
	two(&lists[i], &lists[j]) // ERROR: `two` requires `owns a and owns b`, but `owns &lists[j]` isn't proved
}

overlapping_parts :: proc(lists: []List, i, j: int) {
	two_parts(lists[:i], lists[i:])
	two_parts(lists[:i], lists[j:]) // ERROR: `two_parts` requires `owns a and owns b`, but `owns lists[j:]` isn't proved
}

part_of_part :: proc(lists: []List) {
	part := lists[1:]
	two_parts(part[1:], lists[:2])
	two_parts(part[1:], lists[:3]) // ERROR: `two_parts` requires `owns a and owns b`, but `owns lists[:3]` isn't proved
}

part_and_element :: proc(lists: []List, i: int) {
	with_lists(&lists[i], lists[:i])
	with_lists(&lists[i], lists[i + 1:])
	with_lists(&lists[i], lists[i:]) // ERROR: `with_lists` needs live memory in `lists` and everything reachable from it, but `lists[i:]` isn't proved to be in live memory
}

element_and_whole :: proc(lists: []List) {
	with_lists(&lists[0], lists) // ERROR: `with_lists` needs live memory in `lists` and everything reachable from it, but `lists` isn't proved to be in live memory
}

element_and_dynamic_whole :: proc(lists: [dynamic]List) {
	with_lists(&lists[0], lists[:]) // ERROR: `with_lists` needs live memory in `lists` and everything reachable from it, but `lists[:]` isn't proved to be in live memory
}

part_and_whole :: proc(table: ^Table) {
	with_part(table.lists[:2], table.lists[2:])
	with_part(table.lists[:2], table.lists[:]) // ERROR: `with_part` needs live memory in `lists` and everything reachable from it, but `table.lists[:]` isn't proved to be in live memory
}

read_without_element :: proc(lists: []List) -> int {
	take(&lists[1])
	lists[0].count = 1
	return lists[1].count // ERROR: `lists[1].count` isn't proved to be in live memory
}

written_without_element :: proc(lists: []List, i: int) {
	take(&lists[1])
	lists[i].count = 1 // ERROR: `lists[i].count` isn't proved to be in live memory
}

used_through_pointer :: proc(lists: []List) {
	p := &lists[1]
	take(&lists[1])
	p.count = 1 // ERROR: `p.count` isn't proved to be in live memory
}

read_without_part :: proc(lists: []List, n: int) {
	take_part(lists[:n])
	if n < len(lists) {
		lists[n].count = 1
	}
	if n > 0 {
		lists[n - 1].count = 1 // ERROR: `lists[n - 1].count` isn't proved to be in live memory
	}
}

copied_without_part :: proc(lists: []List, others: []List) {
	take_part(lists[:1])
	copy(others, lists) // ERROR: elements of `lists` aren't proved to be in live memory
}

array_without_element :: proc(table: ^Table) -> [4]List {
	take(&table.lists[2])
	table.count = 1
	return table.lists // ERROR: `table.lists` isn't proved to be in live memory
}

iterated_without_element :: proc(lists: []List) {
	take(&lists[2])
	for list in lists { // ERROR: needs live memory in `lists` and everything reachable from it, but `lists` isn't proved
		_ = list
	}
}

freed_element :: proc(lists: []List, a: Allocator) {
	keep(&lists[0])
	p := &lists[0]
	keep(p)
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, but only `owns p` is proved
}

deleted_part :: proc(lists: []List, a: Allocator) {
	part := lists[:1]
	keep_part(part)
	delete(part, a) // ERROR: `delete(part, a)` needs `owns part from a`, but only `owns part` is proved
}

deleted_empty_part :: proc(lists: []List, a: Allocator) {
	part := lists[:0]
	keep_part(part)
	delete(part, a) // ERROR: `delete(part, a)` needs `owns part from a`, but only `owns part` is proved
}

deleted_without_element :: proc(lists: []List, a: Allocator) {
	take(&lists[0])
	delete(lists, a) // ERROR: `delete(lists, a)` needs `owns lists from a`, which isn't proved
}

used_after_delete :: proc(lists: []List, a: Allocator) {
	p := &lists[0]
	keep(p)
	delete(lists, a)
	p.count = 1 // ERROR: `p.count` isn't proved to be in live memory
}

part_after_delete :: proc(lists: []List, a: Allocator) {
	part := lists[1:]
	keep_part(part)
	delete(lists, a)
	part[0].count = 1 // ERROR: `part[0].count` isn't proved to be in live memory
}

after_reset :: proc(lists: []List, a: Allocator) {
	p := &lists[0]
	keep(p)
	free_all(a)
	p.count = 1 // ERROR: `p.count` isn't proved to be in live memory
}

variable_without_element :: proc() {
	lists: [2]List
	take(&lists[1])
	lists[0].count = 1
} // ERROR: `lists` ends here, but `owns &lists` isn't proved

after_block :: proc() {
	p: ^List
	{
		lists: [2]List
		p = &lists[1]
		keep(p)
	}
	p.count = 1 // ERROR: `p.count` isn't proved to be in live memory
}

moved_without_element :: proc(table: ^Table, p: ^^Table, a: Allocator) {
	take(&table.lists[0])
	p^ = table // ERROR: `p^` is in memory from `a`, so it can contain only pointers `in a`, but `table in a` isn't proved
}

moved_element :: proc(lists: []List, p: ^^List, a: Allocator) {
	first := &lists[0]
	clear_list(first)
	lists[1].first = nil
	p^ = first // ERROR: `lists in a` needs the same for all its pointers
	delete(lists, a)
}

borrowed_from_element :: proc(lists: []List) {
	found := find(&lists[0])
	keep(&lists[0])
	if found != nil {
		found.value = 1 // ERROR: `found.value` isn't proved to be in live memory
	}
}

borrowed_element :: proc(lists: []List, a: Allocator) {
	found := first_list(lists)
	keep(&lists[0])
	found.count = 1 // ERROR: `found.count` isn't proved to be in live memory
}

// Both parts are empty, so the memory can be the same, but nothing may follow from it.
empty_part_twice :: proc(lists: []List, p: ^Node, a: Allocator) {
	empty := lists[:0]
	two_parts(empty, empty) // ERROR: `two_parts` requires `owns a and owns b`, but `owns empty` isn't proved
	free(p, a)
}

// `lists` can be an empty part.
empty_part :: proc(lists: []List, p: ^Node, a: Allocator) {
	if lists != nil && len(lists) == 0 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

removed_without_element :: proc(lists: ^[dynamic]List) {
	take(&lists[1])
	ordered_remove(lists, 0) // ERROR: elements of `lists` aren't proved to be in live memory
}

appended_without_element :: proc(lists: ^[dynamic]List) {
	take(&lists[1])
	append(lists, List{}) // ERROR: `append(lists, List{})` needs `owns lists^`, which isn't proved
}

element_after_append :: proc(lists: ^[dynamic]List) {
	p := &lists[0]
	keep(p)
	append(lists, List{})
	p.count = 1 // ERROR: `p.count` isn't proved to be in live memory
}

lost_in_loop :: proc(lists: []List) {
	for i in 0 ..< len(lists) { // ERROR: invariant `owns lists` must hold after each iteration, but `owns lists` isn't proved
		take(&lists[0])
	}
}

number_changed_in_element :: proc(lists: []List, p: ^Node, a: Allocator) {
	lists[0].count = 5
	keep(&lists[0])
	if lists[0].count == 5 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

swap_nodes :: proc(nodes: []^Node, a: Allocator) {
	if len(nodes) > 1 {
		nodes[0], nodes[1] = nodes[1], nodes[0]
	}
}

take_nodes :: proc(nodes: []^Node, a: Allocator) {
}

free_nodes :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
}

// The callee could have moved the elements.
element_moved :: proc(nodes: []^Node, a: Allocator) {
	first := nodes[0]
	swap_nodes(nodes[:2], a)
	free(nodes[0], a)
	free(first, a) // ERROR: `free(first, a)` needs `owns first from a`, which isn't proved
}

freed_part :: proc(nodes: []^Node, count: int, a: Allocator) {
	free_nodes(nodes[:count], a)
	free_nodes(nodes[count:], a)
	free_nodes(nodes[count:], a) // ERROR: `free_nodes` requires `each n in nodes: owns n from a`
}

wrong_part_freed :: proc(nodes: []^Node, count: int, a: Allocator) {
	free_nodes(nodes[:count], a)
	if count > 0 {
		nodes[count - 1].value = 1 // ERROR: `nodes[count - 1].value` isn't proved to be in live memory
	}
}

missing_element :: proc(nodes: []^Node, a: Allocator) {
	free(nodes[1], a)
	swap_nodes(nodes[2:], a)
	swap_nodes(nodes[1:], a) // ERROR: for element `nodes[0]`, but `owns nodes[1:][0] from a` isn't proved
}

copied_fixed :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	other := nodes
	swap_nodes(nodes[:2], a)
	free(other[3], a)
	free(nodes[0], a)
	free(other[0], a) // ERROR: `free(other[0], a)` needs `owns other[0] from a`, which isn't proved
}

fixed_freed_twice :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	free_nodes(nodes[1:3], a)
	free(nodes[0], a)
	free(nodes[3], a)
	free(nodes[2], a) // ERROR: `free(nodes[2], a)` needs `owns nodes[2] from a`, which isn't proved
}

// `taken` has the elements now.
given_part :: proc(nodes: []^Node, a: Allocator) {
	take_nodes(nodes[:1], a)
	nodes[1].value = 1
	free(nodes[0], a) // ERROR: `nodes[0]` isn't proved to be in live memory
}

read_field_without_element :: proc(table: ^Table) -> int {
	take(&table.lists[2])
	table.lists[1].count = 1
	return table.lists[2].count // ERROR: `table.lists[2].count` isn't proved to be in live memory
}

freed_before_part :: proc(nodes: []^Node, a: Allocator) {
	free(nodes[0], a)
	swap_nodes(nodes[1:], a)
	nodes[1].value = 1
	free(nodes[0], a) // ERROR: `free(nodes[0], a)` needs `owns nodes[0] from a`, which isn't proved
}

// The callee could have replaced and freed the original nodes.
copy_of_changed :: proc(nodes: [4]^Node, a: Allocator) {
	nodes := nodes
	other := nodes
	swap_nodes(nodes[:2], a)
	nodes[1].value = 1
	free(other[0], a) // ERROR: `free(other[0], a)` needs `owns other[0] from a`, which isn't proved
}

copy_differs :: proc(nodes: [4]^Node, p: ^Node, a: Allocator) {
	nodes := nodes
	other := nodes
	swap_nodes(nodes[:2], a)
	first := other[0]
	if nodes[0] != first {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

copied_unknown_element :: proc(a: Allocator) -> int {
	lists := make([]List, 3, a)
	others := make([]List, 3, a)
	if len(lists) < 3 || len(others) < 3 {
		return 0
	}
	keep(&lists[0])
	copy(others, lists)
	return count_of(others) // ERROR: `count_of` needs live memory in `lists` and everything reachable from it, but
}

keep_names :: proc(names: []string) {
}

unknown_part :: proc(a: Allocator) {
	names := make([]string, 3, a)
	if len(names) == 3 && names[2] == "a" {
		keep_names(names[:2])
		if names[2] == "a" && names[0] == "a" { // ERROR: `names[0]` isn't proved to be in live memory
			return
		}
	}
}

take_text :: proc(text: string) {
}

compared_without_part :: proc(text: string) -> bool {
	take_text(text[:1])
	return text == "a" // ERROR: `text` isn't proved to be in live memory
}

freed_part_before_another :: proc(nodes: []^Node, a: Allocator) {
	free_nodes(nodes[:1], a)
	swap_nodes(nodes[1:], a)
	nodes[1].value = 1
	nodes[0].value = 1 // ERROR: `nodes[0].value` isn't proved to be in live memory
}

// Another element was already missing before the loop.
another_lost_in_loop :: proc() {
	lists: [3]List
	take(&lists[0])
	for _ in 0 ..< 2 { // ERROR: `owns &lists without [0]` must hold after each iteration, because it holds before the loop
		take(&lists[1])
	}
} // ERROR: `lists` ends here, but `owns &lists` isn't proved

loop_without_element :: proc() {
	lists: [3]List
	take(&lists[0])
	for _ in 0 ..< 2 {
		keep(&lists[1])
		lists[2].count += 1
	}
} // ERROR: `lists` ends here, but `owns &lists` isn't proved
