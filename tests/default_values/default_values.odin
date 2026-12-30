package default_values

import "base:runtime"

Allocator :: runtime.Allocator

Color :: enum {
	Red,
	Green,
}

Node :: struct {
	next: ^Node,
	name: string,
}

Options :: struct {
	name: string,
	next: ^Node,
}

NAME :: "name"
LIMIT :: 5
counter := 3

many :: proc(
	n: ^Node, limit: int = LIMIT, name := NAME, text := "text", next: ^Node = nil, options: Options = {},
	color := Color.Green, other: Color = .Red, negative := -1, count := counter, factor: f32 = 1, is_ready := true,
	sizes := [2]int{1, 2}, loc := #caller_location, code := #caller_expression, n_code := #caller_expression(n),
) -> int {
	if next != nil || options.next != nil {
		return next.name != "" ? 1 : 2
	}
	return len(name) + len(text) + len(options.name) + len(code) + len(n_code)
}

use_many :: proc(n: ^Node) -> int {
	return many(n) + many(n, 3) + many(n, name = n.name, count = 1)
}

// Contracts can rely on default values.
free_unless :: proc(n: ^Node, a: Allocator, keep: bool = false, limit: int = LIMIT, count := 0x10, only: ^Node = nil) {
	if !keep && limit == 5 && count == 16 && only == nil {
		free(n, a)
	}
}

use_free :: proc(a: Allocator) {
	n := new(Node, a)
	if n != nil {
		free_unless(n, a)
	}
}

pick :: proc(first: string, second := NAME) -> string {
	return first if first != "" else second
}

use_pick :: proc(a: Allocator) -> string {
	n := new(Node, a)
	if n == nil {
		return ""
	}
	name := pick(n.name)
	free(n, a)
	return name
}

first_or :: proc(name := "none") -> string {
	return name
}

// The result can't be from any memory, so it's static.
use_first_or :: proc() -> string {
	return first_or()
}

result :: proc(a: Allocator) -> (is_freed := true, color := Color.Red, name := NAME) {
	n := new(Node, a)
	if n == nil {
		return
	}
	free(n, a)
	if !is_freed || color != .Red {
		n.name = name
	}
	return
}

use_result :: proc(a: Allocator) -> string {
	_, _, name := result(a)
	return name
}
