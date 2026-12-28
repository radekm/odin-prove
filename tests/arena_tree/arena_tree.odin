package arena_tree

import "base:runtime"

Allocator :: runtime.Allocator

Tree :: struct {
	child, parent: ^Tree,
}

insert :: proc(root: ^Tree, a: Allocator) -> ^Tree {
	added := new(Tree, a)
	if root == nil {
		return added
	}
	n := root
	for n.child != nil {
		n = n.child
	}
	n.child = added
	added.parent = root
	return root
}

build_and_free :: proc(a: Allocator) {
	root := insert(nil, a)
	root = insert(root, a)
	root.child = nil
	free_all(a)
}
