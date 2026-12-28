package arena_errors

import "base:runtime"

Allocator :: runtime.Allocator

Tree :: struct {
	child, parent: ^Tree,
	value:         int,
}
Named :: struct {
	name: string,
}
Holder :: struct {
	allocator: Allocator,
}

insert :: proc(root: ^Tree, a: Allocator) -> ^Tree {
	added := new(Tree, a)
	added.parent = root
	return added
}

bad_use_after_free_all :: proc(a: Allocator) {
	root := insert(nil, a)
	free_all(a)
	root = insert(root, a) // ERROR: `insert` requires `root in a`, but `root in a` isn't proved
}

bad_child_from_other_arena :: proc(a, b: Allocator) {
	root := insert(nil, a)
	child := new(Tree, b)
	root.child = child // ERROR: but `child in a` isn't proved, only `owns child from b` is
}

bad_free_shared :: proc(a: Allocator) {
	p := new(Tree, a)
	q := insert(p, a)
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	q.value = 1
}

bad_block_after_reset :: proc(a: Allocator) {
	p := new(Tree, a)
	free_all(a)
	p.value = 1 // ERROR: `p.value` isn't proved to be in live memory
}

bad_free_after_reset :: proc(a: Allocator) {
	p := new(Tree, a)
	free_all(a)
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`
}

bad_stored_block :: proc(a, b: Allocator) -> ^Tree {
	p, q := new(Tree, a), new(Tree, b)
	p.child = q
	return p // ERROR: `p in a` needs the same for all its pointers
}

bad_foreign_content :: proc(p, q: ^Tree, a, b: Allocator) {
	p.child = q // ERROR: but `q in a` isn't proved
}

bad_without_arena :: proc(a: Allocator) {
	free_all(a) // ERROR: `free_all(a)` needs `arena(a)`, which isn't proved
}

// Nothing says that `h.allocator` is different from `b`.
bad_unknown_allocator :: proc(h: ^Holder, p, q: ^Tree, a, b: Allocator) {
	free_all(b)
	q.value = 1
	p.value = 1 // ERROR: `free_all(b)`, `h.allocator` may be the same arena as `b`
}

reset :: proc(a: Allocator) {
	free_all(a)
}

bad_reset_by_call :: proc(a: Allocator) {
	root := insert(nil, a)
	reset(a)
	root.value = 1 // ERROR: `root.value` isn't proved to be in live memory
}

reset_and_use :: proc(a, b: Allocator) {
	p := new(Tree, a)
	free_all(b)
	p.value = 1
}

bad_same_arena :: proc(a: Allocator) {
	reset_and_use(a, a) // ERROR: `reset_and_use(a, a)` uses `a`, but `arena(a)` isn't owned here
}

reset_both :: proc(a, b: Allocator) {
	p := new(Tree, a)
	free_all(b)
	p.value = 1
}

bad_same_arenas :: proc(a: Allocator) {
	reset_both(a, a) // ERROR: `reset_both` requires `arena(a) and arena(b)`, but `arena(a)` isn't proved
}

bad_reset_without_right :: proc(a: Allocator) {
	reset(a) // ERROR: `reset` requires `arena(a)`, but `arena(a)` isn't proved
}

bad_reset_in_loop :: proc(a: Allocator) {
	root := insert(nil, a)
	for i := 0; i < 2; i += 1 {
		root.value = 1 // ERROR: `root.value` isn't proved to be in live memory
		free_all(a)
	}
}

bad_after_loop :: proc(a: Allocator) {
	root := new(Tree, a)
	for i := 0; i < 2; i += 1 {
		free_all(a)
	}
	root.value = 1 // ERROR: `root.value` isn't proved to be in live memory
}

bad_hidden_arena :: proc(a: Allocator) {
	for i := 0; i < 2; i += 1 {
		free_all(a) // ERROR: `arena(a)` is owned outside of the loop, but no invariant mentions it
	}
}

bad_invariant :: proc(a: Allocator) {
	root := insert(nil, a)
	for i := 0; i < 2; i += 1 { // ERROR: invariant `arena(a) and root in a` must hold after each iteration
		free_all(a)
	}
}

bad_ending :: proc(a: Allocator) -> ^Tree {
	root := insert(nil, a)
	free_all(a)
	return root // ERROR: `bad_ending` ensures `return in a`
}

bad_owned_and_shared :: proc(a: Allocator) -> ^Tree {
	return new(Tree, a) // ERROR: `bad_owned_and_shared` ensures `return in a and
}

bad_argument :: proc(a: Allocator) {
	root := insert(nil, a)
	root = insert_after_reset(root, reset_and_return(a), a) // ERROR: `insert_after_reset` requires `root in a`
}

reset_and_return :: proc(a: Allocator) -> int {
	free_all(a)
	return 0
}

insert_after_reset :: proc(root: ^Tree, number: int, a: Allocator) -> ^Tree {
	return insert(root, a)
}

bad_place :: proc(a: Allocator) {
	root := insert(nil, a)
	root.value = reset_and_return(a) // ERROR: `root.value` isn't proved to be in live memory
}

bad_pool :: proc(p, q: ^Tree, a: Allocator) {
	reset_pool(p, a)
	q.value = 1 // ERROR: `q.value` isn't proved to be in live memory
}

reset_pool :: proc(p: ^Tree, a: Allocator) {
	free_all(a)
}

bad_allocation_without_arena :: proc(a: Allocator) {
	give_up(a)
	_ = new(Tree, a) // ERROR: `new(Tree, a)` uses `a`, but `arena(a)` isn't owned here
}

give_up :: proc(a: Allocator) {
}

give_up_sometimes :: proc(p: ^Tree, a: Allocator) {
	_ = new(Tree, a) // ERROR: `new(Tree, a)` uses `a`, but `arena(a)` isn't owned here
}

bad_list_of_blocks :: proc(first: ^Tree, a: Allocator) {
	_ = insert(first, a) // ERROR: needs the same for all its pointers
}

not_supported_yet :: proc(a: Allocator) -> ^Named {
	return new(Named, a) // UNPROVED: value of type `string` in memory which is `in a`
}
