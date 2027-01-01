package borrowed

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	names: []string,
	value: int,
}
View :: struct {
	node:  ^Node,
	title: string,
}

find :: proc(first: ^Node, name: string) -> ^Node {
	for n := first; n != nil; n = n.next {
		if n.name == name {
			return n
		}
	}
	return nil
}

find_recursive :: proc(first: ^Node, value: int) -> ^Node {
	if first == nil || first.value == value {
		return first
	}
	return find_recursive(first.next, value)
}

// The local variable hides the parameter.
find_hidden :: proc(first, other: ^Node) -> ^Node {
	first := first
	for first != nil && first.value != other.value {
		first = first.next
	}
	return first
}

find_hidden_field :: proc(view: View, other: ^Node) -> ^Node {
	view := view
	for view.node != nil && view.node.value != other.value {
		view.node = view.node.next
	}
	return view.node
}

// Two sources, the result can be from any of them.
longer :: proc(first, second: ^Node, title: string) -> (result: ^Node, name: string) {
	n, m := first, second
	name = title
	for n != nil && m != nil {
		n, m = m.next, n.next
	}
	if n == nil {
		return m, name
	}
	return n, n.name
}

name_of :: proc(n: ^Node) -> string {
	if n == nil {
		return "none"
	}
	return n.name
}

names_of :: proc(view: View) -> []string {
	return view.node.names
}

look :: proc(n: ^Node) {
	if n != nil {
		n.value += 1
	}
}

use_owned :: proc(first: ^Node, scratch, a: Allocator) {
	name := strings.clone("x", scratch) // UNPROVED: the contract of `strings.clone` is trusted
	found := find(first, name)
	free_all(scratch)
	if found == nil {
		return
	}
	found.value = 1
	look(found)
	next := found.next
	if next != nil {
		next.value += found.value
	}
	other := find_recursive(next, 5)
	if first != nil {
		first.value = 3
		look(first)
		if first.next != nil {
			first.next.value = 4
		}
	}
	added := new(Node, a)
	free(added, a)
	if other != nil {
		other.value = 2
		_ = strings.clone(other.name, a)
	}
	destroy(first, a)
}

destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

// Memory from an arena is still only `in a`, so it can be stored there.
use_shared :: proc(first: ^Node, a: Allocator) -> ^Node {
	found := find(first, "x")
	if found != nil {
		found.next = first
		found.name = name_of(first)
	}
	return found
}

use_live :: proc(first, second: ^Node) -> ^Node {
	look(second)
	return find(first.next, second.name)
}

use_static :: proc(n: ^Node, a: Allocator) {
	name := name_of(nil)
	free(n, a)
	_ = strings.clone(name, a)
}

// Parts of the list are unfolded, but nothing is lost.
use_unfolded :: proc(first: ^Node, a: Allocator) {
	found := find_recursive(first, 1)
	if first != nil && first.next != nil {
		first.next.value = 1
		first.value = first.next.value
	}
	look(found)
	if found == first && first != nil {
		found.value = 1
		free(found, a)
	}
}

// The other list can be freed.
use_two :: proc(first, second: ^Node, a: Allocator) {
	found := find(first, "x")
	destroy(second, a)
	look(found)
	n, name := longer(first, found, "title")
	look(n)
	_ = strings.clone(name, a)
	destroy(first, a)
}

use_in_loop :: proc(first: ^Node, a: Allocator) {
	found := find_recursive(first, 1)
	if found == nil {
		return
	}
	for i := 0; i < 3; i += 1 {
		found.value += 1
		look(found)
	}
	look(first)
}

use_names :: proc(first: ^Node, a: Allocator) {
	view: View
	view.node = first
	if first == nil {
		return
	}
	names := names_of(view)
	for name in names {
		_ = strings.clone(name, a)
	}
	for name in names_of(view) {
		_ = strings.clone(name, a)
	}
	free(first, a)
}

// The list which owns the memory changes in each iteration.
find_in_loop :: proc(first: ^Node, a: Allocator) {
	n := first
	found: ^Node
	for n != nil {
		found = find_recursive(n, 1)
		if found != nil {
			break
		}
		next := n.next
		free(n, a)
		n = next
	}
	look(found)
}

forward :: proc(first: ^Node, a: Allocator) -> ^Node {
	return find(first, "x")
}

// Keywords are recognized by their position.
keyword :: proc(from: ^Node, live: ^Node) -> ^Node {
	return from
}

use_trusted :: proc(first: ^Node, a: Allocator) {
	found := trusted(first)
	look(found)
	free(first, a)
}

trusted :: proc(first: ^Node) -> ^Node {
	return first
}

// The whole list is moved to the arena.
store_to_arena :: proc(first, kept: ^Node, a: Allocator) {
	kept.next = find(first, "")
}
