package each

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	name:  string,
	next:  ^Node,
	value: int,
	names: [2]string,
}

Table :: struct {
	names: [4]string,
	extra: []string,
	count: int,
}

look :: proc(s: string) {
}

look_at_all :: proc(xs: []string) {
}

first :: proc(xs: []string) -> string {
	return xs[0] if len(xs) > 0 else ""
}

split_lines :: proc(s: string, a: Allocator) -> []string {
	return strings.split(s, "\n", a) // UNPROVED: the contract of `strings.split` is trusted
}

// The parts can be used until `s` is freed, the slice is freed separately.
use_split :: proc(s: string, a: Allocator) -> int {
	lines := split_lines(s, a)
	defer delete(lines, a)
	if len(lines) == 0 {
		return 0
	}
	count := 0
	for line in lines {
		if line != "" && line[0] == '#' {
			count += 1
		}
	}
	look(lines[0])
	look_at_all(lines[1:])
	return count + len(first(lines))
}

// Elements are still live after the slice is freed.
first_line :: proc(s: string, a: Allocator) -> string {
	lines := split_lines(s, a)
	res := lines[0] if len(lines) > 0 else ""
	delete(lines, a)
	return res
}

// The loop fills the slice.
prefixes :: proc(s: string, a: Allocator) -> []string {
	parts := make([]string, len(s), a)
	for i := 0; i < len(parts); i += 1 {
		parts[i] = s[:i]
		if i > 0 {
			look(parts[i - 1])
		}
	}
	return parts
}

// All elements are empty.
empty :: proc(count: int, s: string, a: Allocator) -> []string {
	return make([]string, count, a)
}

owned_text :: proc(s: string, a: Allocator) -> int {
	parts := prefixes(s, a)
	total := 0
	for part in parts {
		total += len(part)
	}
	delete(parts, a)
	delete(s, a)
	return total
}

copies :: proc(xs: []string, a, b: Allocator) -> []string {
	res := make([]string, len(xs), a)
	for x, i in xs {
		if i < len(res) {
			res[i] = strings.clone(x, b) // UNPROVED: the contract of `strings.clone` is trusted
		}
	}
	return res
}

use_copies :: proc(xs: []string, a, b: Allocator) {
	res := copies(xs, a, b)
	look_at_all(res)
	if len(res) > 0 {
		add_to(res, "x")
	}
	delete(res, a)
}

add_to :: proc(xs: []string, x: string) {
	xs[0] = x
}

swap :: proc(xs: []string, i, j: int) {
	xs[i], xs[j] = xs[j], xs[i]
}

reverse :: proc(xs: []string) {
	for i := 0; i < len(xs) / 2; i += 1 {
		swap(xs, i, len(xs) - 1 - i)
	}
}

last :: proc(xs: []string) -> string {
	reverse(xs)
	return xs[0]
}

use_last :: proc(s: string, a: Allocator) -> string {
	parts := split_lines(s, a)
	if len(parts) == 0 {
		return ""
	}
	res := last(parts)
	delete(parts, a)
	return res
}

// Nothing is said about `next`.
named_nodes :: proc(s: string, other: ^Node, a: Allocator) -> []Node {
	nodes := make([]Node, len(s), a)
	for &n, i in nodes {
		n.name = s[i:]
		n.names[0] = s
		n.next = other
	}
	return nodes
}

use_named_nodes :: proc(s: string, a: Allocator) -> string {
	other := new(Node, a)
	nodes := named_nodes(s, other, a)
	free(other, a)
	defer delete(nodes, a)
	for n in nodes {
		if n.name == "x" {
			return n.names[1]
		}
	}
	return nodes[0].name if len(nodes) > 0 else ""
}

in_arena :: proc(names: ^[4]string, a: Allocator) {
	names[1] = strings.clone(names[0], a)
}

use_in_arena :: proc(a: Allocator) {
	names: [4]string
	in_arena(&names, a)
	for i in 0 ..< len(names) {
		names[i] = strings.clone(names[0], a)
	}
	in_arena(&names, a)
	look(names[2])
	free_all(a)
}

// Owned nodes are moved to the arena.
nodes_in_arena :: proc(a, b: Allocator) -> []^Node {
	nodes := make([]^Node, 2, b)
	if len(nodes) == 2 {
		n := new(Node, a)
		nodes[0], nodes[1] = n, n
	}
	return nodes
}

table_names :: proc(t: ^Table, s: string, a: Allocator) {
	t.names[t.count] = s[1:]
	if len(t.extra) > 0 {
		t.extra[0] = t.names[0]
	}
}

use_table :: proc(s: string, a: Allocator) {
	t := Table{extra = make([]string, 3, a)}
	if t.extra == nil {
		return
	}
	table_names(&t, s, a)
	look(t.names[3])
	look(t.extra[1])
	delete(t.extra, a)
}

by_value :: proc(names: [2]string, a: Allocator) -> string {
	return names[0]
}

use_by_value :: proc(a: Allocator) -> string {
	return by_value({strings.clone("a", a), "b"}, a)
}

hidden :: proc(s: string, a: Allocator) -> []string {
	xs := make([]string, 1, a)
	if len(xs) > 0 {
		xs[0] = s
	}
	return xs
}

trusted :: proc(xs: []string) {
}

use_trusted :: proc(s: string, a: Allocator) {
	parts := split_lines(s, a)
	if parts != nil {
		trusted(parts)
		look(first(parts))
		delete(parts, a)
	}
}
