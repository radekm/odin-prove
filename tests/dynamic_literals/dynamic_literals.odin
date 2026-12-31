#+feature dynamic-literals
package dynamic_literals

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

State :: struct {
	names: [dynamic]string,
	count: int,
}

table := [dynamic]int{1, 2, 3}

numbers :: proc() -> [dynamic]int {
	return {1, 2, 3}
}

use :: proc(a: Allocator, name: string) -> int {
	context.allocator = a
	xs := [dynamic]int{len(name), 2}
	append(&xs, 3)
	ys: [dynamic]int = {5 = 1}
	total := 0
	if len(xs) > 2 && ys != nil {
		total = xs[0] + ys[5] + table[1]
	}
	delete(xs)
	delete(ys)
	xs = {}
	xs = {4}
	delete(xs)
	return total
}

words :: proc(s, t: string) -> [dynamic]string {
	return [dynamic]string{s, t[:len(t) / 2], "end"}
}

state :: proc(name: string) -> int {
	s := State{names = {name}, count = 1}
	defer delete(s.names)
	append(&s.names, "last")
	return len(s.names[0])
}

exact_length :: proc() {
	xs := [dynamic]int{1, 2}
	if len(xs) != 0 && len(xs) != 2 {
		xs[len(xs)] = 1
	}
	delete(xs)
}

in_arena :: proc(n: ^Node, a: Allocator) -> [dynamic]^Node {
	context.allocator = a
	return {n, new(Node), nil}
}

live_nodes :: proc(n: ^Node) {
	xs := [dynamic]^Node{n}
	if len(xs) > 0 {
		xs[0].value = 2
	}
	delete(xs)
}
