package borrowed_loops

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next:     ^Node,
	children: ^Node,
	name:     string,
	names:    []string,
	value:    int,
}
List :: struct {
	first: ^Node,
	count: int,
}
View :: struct {
	node:  ^Node,
	other: ^Node,
}

create :: proc(a: Allocator) -> ^Node {
	first: ^Node
	for i := 0; i < 3; i += 1 {
		n := new(Node, a)
		if n == nil {
			break
		}
		n.next = first
		first = n
	}
	return first
}

destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

look :: proc(n: ^Node) {
	if n != nil {
		n.value += 1
	}
}

find :: proc(first: ^Node) -> ^Node {
	return first
}

sum_and_destroy :: proc(first: ^Node, a: Allocator) -> int {
	total := 0
	for n := first; n != nil; n = n.next {
		n.value += 1
		total += n.value + first.value
		look(n)
		look(first)
	}
	destroy(first, a)
	return total
}

sum_borrowed :: proc(first: ^Node, a: Allocator) -> int {
	total := 0
	for n := first; n != nil; n = n.next {
		if n.value == 5 {
			return total
		}
		total += n.value
	}
	return total
}

find_and_use :: proc(first: ^Node, a: Allocator) {
	found: ^Node
	for n := first; n != nil; n = n.next {
		if n.value == 1 {
			found = n
			break
		}
	}
	added := new(Node, a)
	free(added, a)
	if found != nil {
		found.value = 2
		look(found.next)
	}
	destroy(first, a)
}

// The source can be a local variable, also when it was assigned before the loop.
local_source :: proc(a: Allocator) {
	list: ^Node
	list = create(a)
	for n := list; n != nil; n = n.next {
		n.value = 1
	}
	destroy(list, a)
}

// It means the value from before the loop.
changed_source :: proc(a: Allocator) {
	first := create(a)
	n := first
	for n != nil {
		n = n.next
	}
	destroy(first, a)
}

// The local variable hides the parameter.
hidden_source :: proc(first: ^Node, a: Allocator) {
	list := first
	first := first
	for first != nil {
		first = first.next
	}
	destroy(list, a)
}

owned_list :: proc(list: ^List, a: Allocator) {
	list.count = 0
	for n := list.first; n != nil; n = n.next {
		list.count += 1
	}
	destroy(list.first, a)
	free(list, a)
}

// Parts of the list are unfolded and other memory is owned by the invariants.
unfolded :: proc(first, other: ^Node, a: Allocator) {
	if first == nil || first.next == nil {
		destroy(other, a)
		return
	}
	first.next.value = 1
	m := other
	for n := first.next; n != nil && m != nil; n = n.next {
		next := m.next
		n.value = m.value
		free(m, a)
		m = next
	}
	destroy(m, a)
	first.next.value = 2
	rest := first.next
	first.next = nil
	destroy(rest, a)
	destroy(first, a)
}

// The pointers are the same, so the memory is still known to be owned.
change_after_loop :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil && n.value != 1 {
		n = n.next
	}
	if n != nil && n == first {
		next := n.next
		n.next = nil
		destroy(next, a)
		free(n, a)
	}
}

copy_list :: proc(first: ^Node, scratch, a: Allocator) -> ^Node {
	copied: ^Node
	for n := first; n != nil; n = n.next {
		temp := strings.clone(n.name, scratch) // UNPROVED: the contract of `strings.clone` is trusted
		_ = temp
		added := new(Node, a)
		if added == nil {
			break
		}
		added.value = n.value
		added.next = copied
		copied = added
		free_all(scratch)
	}
	return copied
}

nested :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		for child := n.children; child != nil; child = child.next {
			child.value = n.value
			names := n.names
			for name in names {
				_ = strings.clone(name, a)
			}
		}
		for other := first; other != n && other != nil; other = other.next {
			other.value += 1
		}
	}
	for m := first; m != nil; m = m.next {
		m.value = 0
	}
}

// The outer loop doesn't go through the list itself.
repeated :: proc(first: ^Node, a: Allocator) {
	for i := 0; i < 3; i += 1 {
		for n := first; n != nil; n = n.next {
			n.value = i
		}
	}
	destroy(first, a)
}

two_sources :: proc(first, second: ^Node, a: Allocator) {
	n, m := first, second
	for n != nil && m != nil {
		n, m = n.next, m.next
	}
	destroy(second, a)
	look(n)
	destroy(first, a)
}

// Either list can be in any of the variables.
joined_sources :: proc(first, second: ^Node, a: Allocator) {
	view: View
	view.node, view.other = first, second
	n, m := first, second
	for n != nil && m != nil {
		n, m = m.next, n.next
	}
	destroy(second, a)
	destroy(first, a)
}

// One field is a live parameter.
partly_live :: proc(view: View, a: Allocator) {
	n := view.other
	for i := 0; n != nil; i += 1 {
		n = n.next
		if i == 5 {
			n = view.node
		}
	}
	destroy(view.node, a)
}

// Memory in an arena stays in it.
in_arena :: proc(first: ^Node, a: Allocator) -> ^Node {
	last: ^Node
	for n := first; n != nil; n = n.next {
		n.children = first
		last = n
	}
	return last
}

// The arena is reset, but the list isn't from there.
reset_other_arena :: proc(first: ^Node, scratch, a: Allocator) {
	for n := first; n != nil; n = n.next {
		free_all(scratch)
	}
	destroy(first, a)
}

last_name :: proc(first: ^Node, a: Allocator) {
	name := "none"
	for n := first; n != nil; n = n.next {
		name = n.name
	}
	_ = strings.clone(name, a)
	destroy(first, a)
}

borrowed_source :: proc(first: ^Node, a: Allocator) {
	found := find(first)
	for n := found; n != nil; n = n.next {
		n.value = 1
	}
	look(found)
	destroy(first, a)
}

guarded :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		n = n.next
	}
	destroy(first, a)
}

empty :: proc(a: Allocator) {
	first: ^Node
	for n := first; n != nil; n = n.next {
		n.value = 1
	}
	destroy(first, a)
}

// `n` starts at owned memory again in each iteration.
restart :: proc(first: ^Node, a: Allocator) {
	n := first
	for i := 0; i < 10; i += 1 {
		if n == nil {
			n = first
		} else {
			n = n.next
		}
	}
	destroy(first, a)
}
