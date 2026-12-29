package fields_errors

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

State :: struct {
	list, other: List,
	current:     ^Node,
	count:       int,
}

keep :: proc(list: ^List) {
}

init :: proc(list: ^List) {
	list.first = nil
}

two :: proc(p, q: ^List) {
}

with_state :: proc(list: ^List, state: ^State) {
}

take :: proc(p: ^List, a: Allocator) {
	free(p, a)
}

set :: proc(p: ^int, value: int) {
	p^ = value
}

find :: proc(list: ^List) -> ^Node {
	return list.first
}

count_of :: proc(state: ^State) -> ^int {
	return &state.count
}

freed_field :: proc(state: ^State, a: Allocator) {
	free(&state.other, a) // ERROR: `free(&state.other, a)` needs `owns &state.other from a`, but only `owns &state.other` is proved
}

freed_first_field :: proc(state: ^State, a: Allocator) {
	free(&state.list, a) // ERROR: `free(&state.list, a)` needs `owns &state.list from a`, but only `owns &state.list` is proved
}

freed_separated_field :: proc(state: ^State, a: Allocator) {
	init(&state.list)
	free(&state.list, a) // ERROR: `free(&state.list, a)` needs `owns &state.list from a`, but only `owns &state.list` is proved
}

freed_by_callee :: proc(state: ^State, a: Allocator) {
	take(&state.list, a) // ERROR: `take` requires `owns p from a`, but `owns &state.list from a` isn't proved, only `owns &state.list` is
}

freed_without_field :: proc(state: ^State, a: Allocator) {
	keep(&state.list)
	free(state, a) // ERROR: `free(state, a)` needs `owns state from a`, which isn't proved
}

used_after_free :: proc(state: ^State, a: Allocator) {
	count := &state.count
	free(state, a)
	count^ = 1 // ERROR: `count^` isn't proved to be in live memory
}

address_after_free :: proc(state: ^State, a: Allocator) {
	free(state, a)
	set(&state.count, 1) // ERROR: `state.count` isn't proved to be in live memory
}

read_without_field :: proc(state: ^State) -> int {
	keep(&state.list)
	state.count = 1
	return state.list.count // ERROR: `state.list.count` isn't proved to be in live memory
}

written_without_field :: proc(state: ^State) {
	keep(&state.list)
	state.other.first = nil
	state.list.first = nil // ERROR: `state.list.first` isn't proved to be in live memory
}

copied_without_field :: proc(state: ^State) -> State {
	keep(&state.list)
	return state^ // ERROR: `state^` isn't proved to be in live memory
}

variable_without_field :: proc() {
	state: State
	keep(&state.list)
	state.count = 1
} // ERROR: `state` ends here, but `owns &state` isn't proved

passed_twice :: proc(state: ^State) {
	two(&state.list, &state.other)
	two(&state.list, &state.list) // ERROR: `two` requires `owns p and owns q`, but `owns &state.list` isn't proved
}

passed_with_structure :: proc(state: ^State) {
	with_state(&state.list, state) // ERROR: `with_state` needs live memory in `state` and everything reachable from it, but `state` isn't proved to be in live memory
}

passed_live_without_field :: proc(state: ^State) -> ^int {
	keep(&state.list)
	return count_of(state) // ERROR: `count_of` needs live memory in `state` and everything reachable from it, but `state` isn't proved to be in live memory
}

used_after_block :: proc() {
	count: ^int
	{
		state: State
		count = &state.count
		count^ = 1
	}
	count^ = 2 // ERROR: `count^` isn't proved to be in live memory
}

stored_field_of_variable :: proc(p: ^^Node, a: Allocator) {
	link: Link
	p^ = &link.node // ERROR: `p^` is in memory from `a`
}

Link :: struct {
	node:   Node,
	target: ^Node,
}

moved_to_arena :: proc(link: ^Link, p: ^^Node, a: Allocator) {
	p^ = &link.node
	link.target = p^
	free(link, a) // ERROR: `free(link, a)` needs `owns link from a`, which isn't proved
}

moved_with_wrong_pointer :: proc(link: ^Link, p: ^^Node, other: ^Node, a: Allocator) {
	link.target = other
	p^ = &link.node // ERROR: `link in a` needs the same for all its pointers, but `other in a` isn't proved
}

moved_without_field :: proc(state: ^State, p: ^^State, a: Allocator) {
	keep(&state.list)
	p^ = state // ERROR: `p^` is in memory from `a`, so it can contain only pointers `in a`, but `state in a` isn't proved
}

reset_arena :: proc(state: ^State, a: Allocator) {
	list := &state.list
	init(list)
	free_all(a)
	list.count = 1 // ERROR: `list.count` isn't proved to be in live memory
}

shared_after_reset :: proc(state: ^State, a: Allocator) {
	count := &state.count
	count^ = 1
	free_all(a)
	count^ = 2 // ERROR: `count^` isn't proved to be in live memory
}

stored_through_live_field :: proc(state: ^State, node: ^Node) {
	current := &state.current
	current^ = node // ERROR: `current^` is in memory which the caller only keeps live, so just numbers, booleans and enumerations can be stored there
}

stored_to_global_field :: proc(node: ^Node) {
	current := &global.current
	current^ = node // ERROR: `current^` is in a global variable
}

global: State

number_changed_through_field :: proc(state: ^State, p: ^Node, a: Allocator) {
	state.count = 1
	set(&state.count, 2)
	if state.count == 1 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

number_read_with_structure :: proc(state: ^State, p: ^Node, a: Allocator) {
	count := &state.count
	count^ = 5
	copy := state^
	if copy.count == 5 {
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

stored_from_another_arena :: proc(link, other: ^Link, a, b: Allocator) {
	link.target = &other.node // ERROR: `link.target` is in memory from `a`, so it can contain only pointers `in a`, but `&other.node in a` isn't proved
}

pointer_changed_through_field :: proc(state: ^State, a: Allocator) {
	current := &state.current
	current^ = nil
	if state.current != nil {
		state.current.value = 1
	}
	init(&state.list)
	state.list.first.value = 1 // ERROR: `state.list.first.value` always accesses memory through `nil`
}

borrowed_from_field :: proc(state: ^State, a: Allocator) {
	found := find(&state.list)
	state.other.first = nil
	if found != nil {
		found.value = 1
	}
	state.list.first = nil
	if found != nil {
		found.value = 2 // ERROR: `found.value` isn't proved to be in live memory
	}
}

borrowed_from_whole :: proc(state: ^State, a: Allocator) {
	count := count_of(state)
	count^ = 1
	init(&state.list)
	count^ = 2 // ERROR: `count^` isn't proved to be in live memory
}

borrowed_from_field_and_freed :: proc(state: ^State, a: Allocator) {
	found := find(&state.list)
	free(state, a)
	if found != nil {
		found.value = 2 // ERROR: `found.value` isn't proved to be in live memory
	}
}

lost_in_loop :: proc(state: ^State) {
	list := &state.list
	for i := 0; i < 3; i += 1 {
		list.count = 1
		state.count = 1 // ERROR: `state.count` isn't proved to be in live memory
	}
}

lost_in_loop_of_variable :: proc() {
	state: State
	for i := 0; i < 3; i += 1 { // ERROR: `owns &state` must hold after each iteration, because it holds before the loop
		if i == 1 {
			keep(&state.list)
		}
	}
}

owned_by_invariant :: proc() {
	state: State
	list := &state.list
	for i := 0; i < 3; i += 1 { // ERROR: `owns &state without .list` must hold after each iteration, because it holds before the loop
		state.count = 1
		if i == 1 {
			keep(&state.other)
		}
		init(list)
	}
}

read_before_owned :: proc(count: int, a: Allocator) {
	state: State
	list := &state.list
	for i := 0; i < count; i += 1 { // ERROR: `state.list.first` can't be read, because its memory isn't owned
		list.count = 1
	}
}

changed_in_loop :: proc(node: ^Node, a: Allocator) {
	state: State
	state.current = node
	current := &state.current
	for i := 0; i < 3; i += 1 {
		if state.current != nil {
			state.current.value = 1 // ERROR: `state.current.value` isn't proved to be in live memory
		}
		free(current^, a)
		current^ = nil
	}
}

other_field_changed_in_loop :: proc(a: Allocator) {
	node: Node
	state: State
	state.current = &node
	list := &state.list
	for i := 0; i < 3; i += 1 {
		state.current.value = 1 // ERROR: `state.current.value` isn't proved to be in live memory
		n := new(Node, a)
		state.current = n
		if n == nil {
			return
		}
		free(n, a)
	}
	list.count = 1
}

through_nil :: proc() {
	state: ^State
	count := &state.count // ERROR: `state.count` always accesses memory through `nil`
	count^ = 1
}
