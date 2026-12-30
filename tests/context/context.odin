package context_allocators

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	name: string,
}

Pool :: struct {
	allocator: Allocator,
	first:     ^Node,
}

make_node :: proc(name: string) -> ^Node {
	n := new(Node)
	if n != nil {
		n.name = strings.clone(name) // UNPROVED: `strings.clone` is trusted
	}
	return n
}

destroy_node :: proc(n: ^Node) {
	if n == nil {
		return
	}
	if n.name != "" {
		delete(n.name)
	}
	free(n)
}

use_node :: proc() {
	n := make_node("name")
	defer destroy_node(n)
	xs := make([]int, 3)
	defer delete(xs)
	n.next = nil
}

make_from :: proc(allocator := context.allocator) -> ^Node {
	return new(Node, allocator)
}

use_from :: proc(a: Allocator) {
	free(make_from())
	free(make_from(), context.allocator)
	free(make_from(a), a)
	allocator := context.allocator
	free(make_from(allocator))
	free(make_from(context.temp_allocator), context.temp_allocator)
}

with_result :: proc(a := context.allocator) -> (n: ^Node, allocator := context.allocator) {
	n = new(Node)
	return
}

temporary :: proc(name: string) -> string {
	return strings.clone(name, context.temp_allocator)
}

use_temporary :: proc() -> int {
	name := temporary("name")
	other := make_node(name)
	destroy_node(other)
	return len(name) if name == "name" else 0
}

frame :: proc() {
	for i in 0 ..< 3 {
		_ = temporary("name")
		free_all(context.temp_allocator)
	}
}

// It can be called with `context.temp_allocator`, because it doesn't need anything from `context` to survive the reset.
work :: proc(scratch: Allocator) {
	n := new(Node, scratch)
	if n != nil {
		n.name = temporary("name")
	}
	use_node()
	free_all(scratch)
	use_node()
}

use_work :: proc() {
	work(context.temp_allocator)
	use_node()
	work(context.temp_allocator)
}

// The caller must pass another arena than `context.allocator`.
build :: proc(scratch: Allocator) -> string {
	name := strings.clone("name", scratch)
	res := strings.concatenate({name, name}) // UNPROVED: `strings.concatenate` is trusted
	free_all(scratch)
	return res
}

use_build :: proc() -> bool {
	res := build(context.temp_allocator)
	defer delete(res)
	return res == "namename"
}

// The same without anything else to say about `context.allocator`.
use_build_twice :: proc(scratch: Allocator) {
	first := build(scratch)
	delete(build(scratch))
	delete(first)
}

put :: proc(pool: ^Pool) {
	pool.allocator = context.allocator
	pool.first = new(Node, pool.allocator)
	free(pool.first)
}

nothing :: proc "contextless" (n: ^Node) -> ^Node {
	return n.next
}

use_nothing :: proc() {
	n := new(Node)
	if n != nil {
		_ = nothing(n)
	}
	free(n)
}

change :: proc(a: Allocator) {
	n := make_node("name")
	defer destroy_node(n) // with the original allocator
	context.allocator = a
	m := make_node("name")
	destroy_node(m)
	if m != n {
		context.allocator = context.temp_allocator
		destroy_node(make_node("name"))
	}
	defer destroy_node(make_node("name"))
	free(new(Node), a)
	{
		defer delete(make([]int, 3), a)
		context.allocator = context.temp_allocator
		free(new(Node), context.temp_allocator)
	}
}

change_in_loop :: proc(a: Allocator) {
	context.allocator = a
	first := new(Node)
	for i in 0 ..< 3 {
		n := new(Node)
		if n != nil {
			n.next = first
		}
		first = n
		context.allocator = context.temp_allocator
		if i == 1 {
			continue
		}
		free(new(Node))
	}
	free(first)
}

changed_copy :: proc(name: string, allocator := context.allocator) -> string {
	context.allocator = allocator
	switch name {
	case "":
		context.allocator = context.temp_allocator
		return strings.clone("name", allocator)
	}
	return strings.clone(name)
}

main :: proc() {
	use_node()
	use_from(context.allocator)
}
