package arenas

import "base:runtime"

Allocator :: runtime.Allocator

Tree :: struct {
	child, parent: ^Tree,
	value:         int,
	extra:         Extra,
}
Extra :: struct {
	other:     ^Tree,
	allocator: Allocator,
}

make_cycle :: proc(a: Allocator) -> ^Tree {
	x, y := new(Tree, a), new(Tree, a)
	x.child = y
	y.parent = x
	y.extra.other = y
	y.extra.allocator = a
	return x
}

read :: proc(p: ^Tree, a: Allocator) -> ^Tree {
	extra := p.extra
	if extra.other != nil && extra.other.child != nil {
		extra.other.child.value += 1
		copy := p^
		return copy.child
	}
	p^ = p.child^
	return p.child.parent
}

// Allocates, but the caller's arena isn't reset, so `p` stays live.
read_after_calls :: proc(p: ^Tree, a: Allocator) {
	q := make_cycle(a)
	p.child = q
	p.value = 1
	q.child.value = 1
}

reset_in_loop :: proc(a, b: Allocator) {
	kept: ^Tree
	for i := 0; i < 3; i += 1 {
		n := new(Tree, b)
		n.child = kept
		kept = n
		t := make_cycle(a)
		t.child.value = 1
		free_all(a)
	}
	if kept != nil {
		kept.value = 1
	}
}

// The loop doesn't mention the arena, so it can only use it.
use_in_loop :: proc(a: Allocator) {
	first := new(Tree, a)
	n := first
	for i := 0; i < 3; i += 1 {
		next := new(Tree, a)
		next.child = n
		n = next
	}
	n.value = 1
	free_all(a)
}

two_arenas :: proc(a, b: Allocator) {
	x, y := make_cycle(a), new(Tree, b)
	free_all(a)
	y.value = 1
	x = make_cycle(a)
	free_all(b)
	x.value = 1
}

reset :: proc(a: Allocator) -> ^Tree {
	free_all(a)
	return make_cycle(a)
}

call_reset :: proc(a: Allocator, b: Allocator) {
	x, y := make_cycle(a), make_cycle(b)
	x = reset(a)
	x.child, y.child = x, y
	free_all(a)
	y.value = 1
}

give_up_arena :: proc(a: Allocator) -> ^Tree {
	return make_cycle(a)
}

keep_result :: proc(a: Allocator) {
	n := give_up_arena(a)
	n.value = 1
}

owned_from_other :: proc(p: ^Tree, a, b: Allocator) {
	free_all(b)
	p.value = 1
	free(p, a)
}

use_pool :: proc(p: ^Tree, a: Allocator) {
	child := new(Tree, a)
	if child == nil {
		return
	}
	p.child = child
	use_pool(child, a)
	free_all(a)
}

use_pools :: proc(p, q: ^Tree, a, b: Allocator) {
	use_pool(p, a)
	q.value = 1
	free_all(b)
}

shared_predicate :: proc(p, q: ^Tree, a: Allocator) {
	p.child = q
	q.child = p
}

maybe_reset :: proc(p: ^Tree, a: Allocator) {
	if p != nil {
		free(p, a)
		free_all(a)
	}
}
