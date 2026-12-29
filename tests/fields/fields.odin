package fields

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

Lists :: struct {
	used, unused: List,
}

State :: struct {
	list:    List,
	lists:   Lists,
	current: ^Node,
	count:   int,
}

push :: proc(list: ^List, value: int, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.value, n.next = value, list.first
	list.first = n
	list.count += 1
}

destroy :: proc(list: ^List, a: Allocator) {
	for n := list.first; n != nil; {
		next := n.next
		free(n, a)
		n = next
	}
	list.first = nil
}

find :: proc(list: ^List, value: int) -> ^Node {
	for n := list.first; n != nil; n = n.next {
		if n.value == value {
			return n
		}
	}
	return nil
}

set :: proc(p: ^int, value: int) {
	p^ = value
}

add_to_state :: proc(state: ^State, a: Allocator) {
	push(&state.list, 1, a)
	push(&state.list, 2, a)
	state.count += state.list.count
}

destroy_state :: proc(state: ^State, a, b: Allocator) {
	destroy(&state.list, a)
	destroy(&state.lists.used, a)
	destroy(&state.lists.unused, a)
	free(state, b)
}

on_heap :: proc(a, b: Allocator) {
	state := new(State, b)
	if state == nil {
		return
	}
	add_to_state(state, a)
	push(&state.lists.used, 1, a)
	push(&state.lists.unused, 2, a)
	state.lists.used.count = 0
	destroy_state(state, a, b)
}

on_stack :: proc(a: Allocator) -> int {
	state: State
	defer destroy(&state.list, a)
	push(&state.list, 1, a)
	list := &state.list
	push(list, 2, a)
	list.count += 1
	if state.list.first != nil {
		state.list.first.value = 3
	}
	copy := state
	return copy.list.count
}

in_result :: proc(a: Allocator) -> (state: State) {
	push(&state.list, 1, a)
	return
}

// The address is the same whenever it's computed and writes through it can be seen.
same_memory :: proc(p: ^Node, state: ^State, a: Allocator) {
	first, second := &state.count, &state.count
	first^ = 5
	if first != second || state.count != 5 || second^ != 5 {
		free(p, a)
	}
	state.count = 6
	if first^ != 6 || &state.lists.used == &state.lists.unused {
		free(p, a)
	}
}

// The field is still borrowed when another one changes.
other_field_changed :: proc(state: ^State, a: Allocator) {
	found := find(&state.list, 1)
	state.current = found
	state.lists.used.first = nil
	if found != nil {
		found.value = 2
	}
}

total :: proc(count: ^int, state: ^State) -> int {
	return count^ + state.count
}

// Live parameters can overlap.
passed_as_live :: proc(state: ^State) -> int {
	set(&state.count, 1)
	set(&state.lists.used.count, 2)
	return total(&state.count, state)
}

numbers_changed :: proc(p: ^Node, a: Allocator) {
	state: State
	state.count, state.lists.used.count = 1, 1
	set(&state.count, 2)
	if state.lists.used.count != 1 {
		free(p, a)
	}
}

in_loop :: proc(count: int, a: Allocator) {
	state: State
	for i := 0; i < count; i += 1 {
		push(&state.list, i, a)
	}
	destroy(&state.list, a)
}

loop_owns_structure :: proc(state: ^State, count: int, a: Allocator) {
	for i := 0; i < count; i += 1 {
		push(&state.list, i, a)
		state.count += 1
	}
}

loop_owns_field :: proc(state: ^State, count: int, a: Allocator) {
	list := &state.list
	for i := 0; i < count; i += 1 {
		push(list, i, a)
	}
	state.count = count
	push(&state.list, 1, a)
}

loop_owns_field_of_variable :: proc(count: int, a: Allocator) {
	state: State
	list := &state.list
	for i := 0; i < count; i += 1 {
		push(list, i, a)
		state.count = i
	}
	state.lists.used = state.list
	destroy(&state.lists.used, a)
}

// The rest of the invariant can read the field after `owns list`.
read_in_invariant :: proc(count: int, a: Allocator) {
	state: State
	list := &state.list
	for i := 0; i < count; i += 1 {
		push(list, i, a)
	}
	destroy(&state.list, a)
}

chain :: proc(n: ^Node, a: Allocator) {
	where_ := &n.next
	added := new(Node, a)
	if added == nil {
		return
	}
	if where_^ == nil {
		where_^ = added
	} else {
		free(added, a)
	}
}

field_of_shared :: proc(n: ^Node, a: Allocator) -> ^int {
	next := &n.next
	next^ = n
	next^.value = 1
	next^ = new(Node, a)
	return &n.value
}

value_of :: proc(n: ^Node) -> ^int {
	return &n.value
}

borrowed_field :: proc(a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	value := value_of(n)
	value^ = 1
	n.value = 2
	value^ = n.value
	free(n, a)
}

Link :: struct {
	node:   Node,
	target: ^Node,
	other:  ^Link,
}

// The whole block becomes `in a`, even though only a field is stored there.
moved_to_arena :: proc(link: ^Link, a: Allocator) {
	added := new(Link, a)
	if added == nil {
		return
	}
	added.target = &added.node
	added.other = added
	link.target = &added.node
	link.target.value = 1
	added.node.next = link.target
}

only_field_given :: proc(state: ^State, a, b: Allocator) {
	take(&state.list, a)
	state.count = 1
	state.current = nil
	push(&state.lists.used, 1, a)
}

take :: proc(list: ^List, a: Allocator) {
	destroy(list, a)
}


// The field is from the same allocator as the structure, so it survives the reset.
reset_other_arena :: proc(a, b: Allocator) {
	state := new(State, a)
	if state == nil {
		return
	}
	push(&state.list, 1, b)
	reset(b)
	state.list.first = nil
	push(&state.list, 2, b)
	free(state, a)
}

reset :: proc(a: Allocator) {
	free_all(a)
}

config: State

// Types of its fields aren't exported.
Large :: struct {
	a0, a1, a2, a3, a4, a5, a6, a7, a8, a9: int,
	b0, b1, b2, b3, b4, b5, b6, b7, b8, b9: int,
	c0, c1, c2, c3, c4, c5, c6, c7, c8, c9: int,
	list:                                   List,
}

in_large_structure :: proc(a: Allocator) {
	large := new(Large, a)
	if large == nil {
		return
	}
	large.list.first = nil
	push(&large.list, 1, a)
	large.b1 = 1
	set(&large.b2, 2)
	push(&large.list, 2, a)
	large.list.count = 1
	destroy(&large.list, a)
	free(large, a)
}

global_field :: proc() {
	set(&config.lists.used.count, 1)
	p := &config.current
	p^ = nil
	if node := config.current; node != nil {
		value := &node.value
		value^ = 1
	}
}

deref_and_parentheses :: proc(p: ^Node, a: Allocator) {
	q := &(p^.value)
	q^ = 1
	r := &(p.value)
	if p.value != 1 || q != r {
		free(p, a)
	}
}
