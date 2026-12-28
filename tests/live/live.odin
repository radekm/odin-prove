package live

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

GREETING :: "hello"

Node :: struct {
	next: ^Node,
	name: string,
	size: Size,
}
Size :: struct {
	width, height: int,
}
View :: struct {
	node:  ^Node,
	names: []string,
	title: string,
	index: int,
}
Text :: struct {
	data:  string,
	count: int,
}

count :: proc(n: ^Node) -> int {
	if n == nil {
		return 0
	}
	n.size.width += 1
	return count(n.next) + 1
}

// The callee can change only numbers, so the list is still owned.
count_owned :: proc(first: ^Node, a: Allocator) {
	_ = count(first)
	n := first
	for n != nil {
		_ = count(n)
		next := n.next
		_ = count(next)
		free(n, a)
		n = next
	}
}

count_block :: proc(n: ^Node, a: Allocator) {
	n.next, n.name = nil, GREETING
	_ = count(n)
	if n.next != nil {
		n.next.size.width = 1 // can't happen
	}
	free(n, a)
}

count_cycle :: proc(a: Allocator) {
	n := new(Node, a)
	n.next = n
	_ = count(n)
	free(n, a)
}

count_shared :: proc(n: ^Node, a: Allocator) {
	added := new(Node, a)
	if added == nil {
		return
	}
	added.name = "added"
	added.next = n
	_ = count(added)
	n.next = added
	_ = count(n)
}

use_view :: proc(view: View, extra: ^View, a: Allocator) -> string {
	total := view.index
	for name in view.names {
		if name != "" && name != view.title {
			total += 1
		}
	}
	for _ in extra.names {
		total += 1
	}
	extra.index = total
	extra.node.size = view.node.size
	return strings.clone(view.title, a) // UNPROVED: the contract of `strings.clone` is trusted
}

pass_view :: proc(n: ^Node, names: []string, a: Allocator) {
	view: View
	view.node, view.names, view.title = n, names, GREETING
	extra := new(View, a)
	extra^ = view
	_ = use_view(view, extra, a)
	free(extra, a)
	n.size.width = 1
}

// `text.data` is owned, `other` is only live.
join :: proc(text: Text, other: Text, a: Allocator) -> string {
	joined := strings.concatenate({text.data, GREETING, "", other.data}, a) // UNPROVED: `strings.concatenate` is trusted
	return joined
}

use_join :: proc(text: Text, a: Allocator) {
	data := strings.clone("data", a)
	if data == "" {
		return
	}
	other: Text
	other.data = data
	joined := join(other, text, a)
	_ = strings.clone(joined, a)
	_ = strings.clone(text.data, a)
}

destroy_text :: proc(text: Text, a: Allocator) {
	_ = strings.clone(text.data, a)
}

names_in_tree :: proc(names: []string, a: Allocator) -> ^Node {
	first: ^Node
	for name in names {
		n := new(Node, a)
		n.name = strings.clone(name, a)
		n.next = first
		first = n
	}
	if first != nil {
		first.name = GREETING
		first.name = ""
	}
	return first
}

// The length is remembered, but the pointer isn't, so iterated variables can't be changed in the loop.
iterate :: proc(names: []string, view: ^View, sizes: []Size, a: Allocator) -> int {
	copy := names
	total := 0
	for name in copy {
		inner := name
		for size in sizes {
			if size.width == 1 {
				break
			}
			total += size.height
		}
		_ = strings.clone(inner, a)
	}
	copy = nil
	for name in copy {
		_ = strings.clone(name, a)
	}
	names := view.names
	for name in names {
		_ = strings.clone(name, a)
	}
	for name in get_names(view, a) {
		_ = strings.clone(name, a)
	}
	return total
}

get_names :: proc(view: ^View, a: Allocator) -> []string {
	return nil
}

owned_sizes :: proc(sizes: []Size, a: Allocator) -> int {
	total := 0
	for size in sizes {
		total += size.width
	}
	return total + sum(sizes)
}

sum_unrolled :: proc(sizes: []Size) -> (total: int) {
	#unroll(4) for size in sizes {
		total += size.width
	}
	return
}

// Structures are passed by value, so the original can be freed during the call.
free_original :: proc(copy: Node, original: ^Node, a: Allocator) -> int {
	free(original, a)
	return copy.size.width + count(copy.next)
}

use_free_original :: proc(a: Allocator) -> int {
	n, m := new(Node, a), new(Node, a)
	if n == nil || m == nil {
		return 0
	}
	n.next = m
	return free_original(n^, n, a)
}

sum :: proc(sizes: []Size) -> (total: int) {
	for size in sizes {
		total += size.width
	}
	return
}

nil_slice :: proc(sizes: []Size, a: Allocator) {
	if sizes == nil {
		return
	}
	_ = sum(sizes)
}
