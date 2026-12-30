package context_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

mix :: proc(a: Allocator) {
	n := new(Node, a)
	free(n) // ERROR: `free(n)` needs `owns n from context.allocator`, but only `owns n from a` is proved
	m := new(Node)
	free(m, context.temp_allocator) // ERROR: but only `owns m from context.allocator` is proved
}

Pool :: struct {
	allocator: Allocator,
}

make_node :: proc() -> ^Node {
	return new(Node, context.temp_allocator) // ERROR: `make_node` ensures `return == nil or owns return from context.allocator`
}

make_from :: proc(allocator := context.allocator) -> ^Node {
	return new(Node, allocator)
}

wrong_default :: proc() {
	free(make_from(), context.temp_allocator) // ERROR: is proved
	free(make_from(context.temp_allocator)) // ERROR: is proved
}

no_arena :: proc() {
	free_all() // ERROR: `free_all()` needs `arena(context.allocator)`, which isn't proved
}

no_temporary_arena :: proc() {
	free_all(context.temp_allocator) // ERROR: needs `arena(context.temp_allocator)`, which isn't proved
}

temporary :: proc() -> ^Node {
	return new(Node, context.temp_allocator)
}

after_reset :: proc() {
	n := temporary()
	free_all(context.temp_allocator)
	if n != nil {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
}

// The caller can pass `context.allocator` as `scratch`.
maybe_same :: proc(scratch: Allocator) {
	n := new(Node)
	free_all(scratch)
	if n != nil {
		n.next = nil // ERROR: `context.allocator` may be the same arena as `scratch`
	}
}

take :: proc(scratch: Allocator) {
}

nothing :: proc() {
}

after_take :: proc(scratch: Allocator) {
	nothing()
	take(scratch)
	nothing() // ERROR: `nothing()` uses `context.allocator`, which may be the same arena as `scratch`, unless a contract of `after_take` mentions `context.allocator`
}

new_after_take :: proc(scratch: Allocator) {
	take(scratch)
	n := new(Node) // ERROR: `new(Node)` uses `context.allocator`, which may be the same arena as `scratch`
	free(n)
}

take_pool :: proc(scratch: Allocator) {
}

after_take_pool :: proc(scratch: Allocator) {
	take_pool(scratch)
	nothing() // ERROR: `nothing()` uses `context.allocator`, which may be the same arena as `scratch`
}

reset :: proc(scratch: Allocator) {
	free(new(Node))
	free_all(scratch)
}

// `reset` could use `context.allocator` after `take` has reset it.
reset_after_take :: proc(scratch, other: Allocator) {
	take(scratch)
	reset(other) // ERROR: `reset(other)` uses `context.allocator`, which may be the same arena as `scratch`
}

build :: proc(scratch: Allocator) -> ^Node {
	n := new(Node)
	free_all(scratch)
	return n
}

bad_build :: proc() {
	free(build(context.allocator)) // ERROR: `build(context.allocator)` uses `context.allocator`, but `arena(context.allocator)` isn't owned here
}

unmentioned_build :: proc(scratch: Allocator) {
	free(build(scratch)) // ERROR: `build(scratch)` uses `context.allocator`, which may be the same arena as `scratch`
}

lost_temporary :: proc() {
	take(context.temp_allocator)
	nothing() // ERROR: `nothing()` uses `context.temp_allocator`, but `arena(context.temp_allocator)` isn't owned here
}

in_loop :: proc() {
	for _ in 0 ..< 3 {
		free_all(context.temp_allocator) // ERROR: is owned outside of the loop, but no invariant mentions it
	}
}

change :: proc(a: Allocator) {
	context.allocator, context.temp_allocator = a, a // ERROR: `context` can be changed only by a separate statement
	defer context.allocator = a // ERROR: `context` can be changed only by a separate statement
	defer {
		context.allocator = a // ERROR: `context` can be changed only by a separate statement
	}
	if context.allocator = a; true { // ERROR: `context` can be changed only by a separate statement
	}
	context.user_index = 1 // ERROR: isn't supported yet
}

change_after_defer :: proc(a, b: Allocator) {
	context.allocator = a
	defer nothing()
	context.allocator = b // ERROR: `context` can't be changed again after `defer`
}

outside_of_block :: proc(a: Allocator) {
	n: ^Node
	{
		context.allocator = a
		n = new(Node)
	}
	free(n) // ERROR: `free(n)` needs `owns n from context.allocator`, but only `owns n from a` is proved
}

inside_of_block :: proc(a: Allocator) {
	n := new(Node)
	context.allocator = a
	free(n) // ERROR: `free(n)` needs `owns n from a`, but only `owns n from context.allocator` is proved
}

old_in_defer :: proc(a: Allocator) {
	n := new(Node, a)
	defer free(n) // ERROR: `free(n)` needs `owns n from context.allocator`, but only `owns n from a` is proved
	context.allocator = a
}

new_node :: proc() -> ^Node {
	return new(Node)
}

passed :: proc(a: Allocator) {
	context.allocator = a
	n := new_node()
	free(n)
	m := new_node()
	context.allocator = context.temp_allocator
	free(m) // ERROR: `free(m)` needs `owns m from context.temp_allocator`, but only `owns m from a` is proved
}

original_in_ensures :: proc(a: Allocator) -> ^Node {
	context.allocator = a
	return new_node() // ERROR: `original_in_ensures` ensures `return == nil or owns return from context.allocator`
}

current_in_loop :: proc(a: Allocator) {
	n := new(Node)
	context.allocator = a
	for _ in 0 ..< 3 { // ERROR: invariant `n == nil or owns n from context.allocator` must hold before the loop
	}
}

nothing_with_lost :: proc(scratch: Allocator) {
	context.allocator = scratch
	take(scratch)
	nothing() // ERROR: `nothing()` uses `context.allocator`, but `arena(scratch)` isn't owned here
}

unknown_allocator :: proc(pool: ^Pool) {
	context.allocator = pool.allocator
	nothing() // UNPROVED: allocator `context.allocator`, which isn't a parameter, isn't supported yet
}

replace :: proc() {
	context = {} // ERROR: isn't supported yet
}

read :: proc() -> int {
	return context.user_index // ERROR: isn't supported yet
}

leave :: proc() -> string {
	return strings.clone("s") // UNPROVED: `strings.clone` is trusted // ERROR: `leave` ensures `live return`
}
