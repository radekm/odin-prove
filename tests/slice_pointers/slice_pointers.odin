package slice_pointers

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	name: string,
}

Name :: distinct string

Names :: []string

Text :: struct {
	rest:  string,
	lines: Names,
}

// Everything is live during the call.
count :: proc(s: ^string, xs: ^[]int) -> int {
	total := len(s) + len(xs)
	for i := 0; i < len(s); i += 1 {
		if s[i] == 'a' {
			total += 1
		}
	}
	for x in xs[1:] {
		total += x
	}
	for &x in xs[:len(xs)] {
		x += 1
	}
	xs[0] += int(s[1:][0])
	return total + sum(xs[:2])
}

sum :: proc(xs: []int) -> int {
	total := 0
	for x in xs {
		total += x
	}
	return total
}

call_count :: proc(a: Allocator) {
	s := "abc"
	xs := make([]int, 3, a)
	count(&s, &xs)
	p := &xs
	if len(p) > 0 {
		p[0] = 1
		x := &p[1]
		x^ = p[0]
	}
	delete(p^, a)
}

skip :: proc(rest: ^string, count: int, a: Allocator) {
	rest^ = rest[count:]
}

skip_all :: proc(s: string, a: Allocator) {
	rest := s
	for len(rest) > 0 {
		skip(&rest, 1, a)
	}
}

// The part is in the same memory as the original string.
split :: proc(rest: ^string, end: int, a: Allocator) -> string {
	part := rest[:end]
	rest^ = rest[end:]
	return part
}

use_split :: proc(s: string, a: Allocator) -> bool {
	rest := s
	first := split(&rest, 1, a)
	second := split(&rest, 1, a)
	return first == second && rest == "x"
}

field :: proc(text: ^Text, a: Allocator) -> string {
	rest, lines := &text.rest, &text.lines
	lines[0] = rest[1:]
	lines[1] = lines[0][1:]
	rest^ = lines[len(lines) - 1]
	return lines[1:][0]
}

first_name :: proc(nodes: ^[]Node) -> string {
	return nodes[0].name
}

change_nodes :: proc(nodes: ^[]Node, a: Allocator) {
	nodes[0].next = &nodes[1]
	nodes[1].name = "x"
	nodes^ = nodes[:1]
}

distinct_name :: proc(name: ^Name) -> Name {
	part := name[1:]
	return part[1:]
}

names: Names

in_global :: proc() -> int {
	p := &names
	p[0] = "x"
	return len(p[0]) + len(p[1:])
}

pointer_to_pointer :: proc(p: ^^[]int) -> int {
	return p^[0] + len(p^)
}

rows :: proc(rows: ^[][2]int, i: int) -> int {
	rows[i][1] = 1
	return rows[i][0] + len(rows[0]) + sum(rows[1][:])
}

// The call can't change the slice.
call_in_index :: proc(xs: ^[]int, other: []int) -> int {
	ys := other
	p := &ys
	return xs[sum(xs^)] + sum(xs[sum(xs[:]):]) + p[sum(xs^)]
}

part_kept :: proc(xs: ^[]int, a: Allocator) {
	part := xs[1:]
	xs^ = nil
	part[0] = 1
}
