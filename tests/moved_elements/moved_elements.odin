package moved_elements

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	name:  string,
	next:  ^Node,
}

Tree :: struct {
	name:     string,
	children: []^Tree,
}

Entry :: struct {
	name:    string,
	is_used: bool,
	node:    ^Node,
}

nodes :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	return nodes
}

dynamic_nodes :: proc(nodes: [dynamic]^Node, a: Allocator) -> []^Node {
	return nodes[:]
}

list :: proc(first: ^Node, a: Allocator) -> ^Node {
	return first
}

tree :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	return t
}

child :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	if t == nil || len(t.children) == 0 {
		return nil
	}
	return t.children[0]
}

forest :: proc(a: Allocator, trees: []^Tree) -> []^Tree {
	return trees
}

rows :: proc(rows: [][]^Node, a: Allocator) -> [][]^Node {
	return rows
}

entries :: proc(entries: []Entry, a: Allocator) -> []Entry {
	return entries
}

make_entries :: proc(a: Allocator) -> []Entry {
	entries := make([]Entry, 3, a)
	for &entry in entries {
		entry.node = new(Node, a)
		entry.is_used = entry.node != nil
	}
	return entries
}

// The rest of the array is known element by element.
used_nodes :: proc(nodes: []^Node, a: Allocator) -> []^Node {
	if len(nodes) > 1 {
		nodes[0].value = 1
		nodes[1] = nil
	}
	return nodes
}

appended :: proc(a: Allocator) -> []^Node {
	nodes := make([dynamic]^Node, a)
	for _ in 0 ..< 3 {
		n := new(Node, a)
		if n != nil && append(&nodes, n) == 0 {
			free(n, a)
		}
	}
	return nodes[:]
}

// Everything from which it's borrowed is moved.
borrowed :: proc(t: ^Tree, a: Allocator) -> ^Tree {
	found := child(t, a)
	return found
}

stored :: proc(root, t: ^Tree, a: Allocator) {
	if len(root.children) > 0 {
		root.children[0] = t
	}
}
