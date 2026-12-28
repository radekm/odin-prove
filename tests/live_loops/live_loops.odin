package live_loops

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next:     ^Node,
	children: ^Node,
	names:    []string,
	name:     string,
	value:    int,
}
View :: struct {
	node:  ^Node,
	title: string,
}

count :: proc(first: ^Node) -> (total: int) {
	n := first
	for n != nil {
		n.value += 1
		total += n.value
		n = n.next
	}
	if first != nil {
		first.value = total
	}
	return
}

// The local variable hides the parameter.
count_hidden :: proc(n: ^Node) -> int {
	n := n
	total := 0
	for ; n != nil; n = n.next {
		total += count(n)
	}
	return total
}

// Which list it is depends on the iteration.
alternate :: proc(first, second: ^Node) -> int {
	n, m := first, second
	total := 0
	for n != nil {
		total += n.value
		n, m = m, n.next
	}
	return total
}

find :: proc(first: ^Node) -> int {
	found: ^Node
	for n := first; n != nil; n = n.next {
		if n.value == 1 {
			found = n
			break
		}
	}
	if found != nil {
		return count(found)
	}
	return 0
}

walk_view :: proc(view: View, extra: ^View) -> int {
	n := view.node
	total := 0
	for n != nil {
		total += n.value
		n = n.next
	}
	view := view
	for view.node != nil {
		total += view.node.value
		view.node = view.node.next
	}
	n = extra.node
	for n != nil {
		total += n.value
		n = n.next
	}
	return total
}

nested :: proc(first: ^Node, a: Allocator) {
	for n := first; n != nil; n = n.next {
		for child := n.children; child != nil; child = child.next {
			child.value = n.value
			names := child.names
			for name in names {
				_ = strings.clone(name, a) // UNPROVED: the contract of `strings.clone` is trusted
			}
		}
		n.value = 0
	}
}

// Both loops change `n`.
nested_same :: proc(first: ^Node) {
	n := first
	outer: for n != nil {
		for n.value > 0 {
			n = n.next
			if n == nil {
				break outer
			}
		}
		n = n.children
	}
}

last_name :: proc(first: ^Node, title: string, a: Allocator) -> string {
	name := title
	names: []string
	for n := first; n != nil; n = n.next {
		name = n.name
		names = n.names
	}
	for other in names {
		_ = strings.clone(other, a)
	}
	return strings.clone(name, a)
}

// Static data and `nil` are always live.
static_or_live :: proc(first: ^Node, a: Allocator) -> string {
	name := "none"
	for n := first; n != nil; n = n.next {
		name = n.name
		if n.value == 0 {
			name = ""
		}
	}
	return strings.clone(name, a)
}

// Resetting the arena or freeing owned memory can't affect live memory.
copy_list :: proc(first: ^Node, scratch, out: Allocator) -> ^Node {
	copied: ^Node
	for n := first; n != nil; n = n.next {
		temp := strings.clone(n.name, scratch)
		added := new(Node, out)
		added.name = strings.clone(temp, out)
		added.next = copied
		copied = added
		free_all(scratch)
	}
	return copied
}

free_while_walking :: proc(owned, first: ^Node, a: Allocator) {
	m := owned
	for n := first; n != nil && m != nil; n = n.next {
		next := m.next
		m.value = n.value
		free(m, a)
		m = next
	}
}

// Keywords are recognized by their position.
keyword :: proc(live: ^Node) {
	live := live
	for live != nil {
		live = live.next
	}
}
