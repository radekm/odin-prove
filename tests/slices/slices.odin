package slices

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
	name:  string,
}
Link :: ^Node
Names :: []string

Table :: struct {
	sizes: []int,
	count: int,
}

sum :: proc(xs: []int) -> int {
	total := 0
	for i := 0; i < len(xs); i += 1 {
		total += xs[i]
	}
	return total
}

swap :: proc(xs: []int, i, j: int) {
	xs[i], xs[j] = xs[j], xs[i]
}

sort :: proc(xs: []int) {
	if len(xs) < 2 {
		return
	}
	middle := 0
	for i := 1; i < len(xs); i += 1 {
		if xs[i] < xs[0] {
			middle += 1
			swap(xs, middle, i)
		}
	}
	swap(xs, 0, middle)
	sort(xs[:middle])
	sort(xs[middle + 1:])
}

create_and_delete :: proc(n: int, a: Allocator) {
	xs, err := make([]int, n, a)
	defer delete(xs, a)
	if err != nil {
		return
	}
	for x in xs {
		_ = x
	}
	sort(xs)
	_ = sum(xs[1:])
}

create :: proc(n: int, a: Allocator) -> []int {
	xs := make([]int, n, a)
	if len(xs) > 0 {
		xs[0] = 1
	}
	return xs
}

pass_created :: proc(a: Allocator) {
	xs := create(5, a)
	if xs == nil {
		return
	}
	xs[4] = 2
	last := &xs[len(xs) - 1]
	last^ += 1
	set(&xs[0], 5)
	delete(xs, a)
}

set :: proc(p: ^int, value: int) {
	p^ = value
}

empty_result_can_be_deleted :: proc(s: string, a: Allocator) {
	copy := strings.clone(s, a) // UNPROVED: the contract of `strings.clone` is trusted
	delete(copy, a)
}

delete_owned :: proc(s: string, xs: []int, a: Allocator) {
	delete(s, a)
	delete(xs, a)
}

call_delete_owned :: proc(a: Allocator) {
	s := strings.clone("s", a)
	xs := make([]int, 3, a)
	if s != "" && len(xs) == 3 {
		delete_owned(s, xs, a)
	}
}

whole_slice :: proc(xs: []int, a: Allocator) {
	ys := xs[:]
	ys = ys[0:]
	ys = ys[:len(xs)]
	delete(ys, a)
}

after_prefix :: proc(s, prefix: string) -> string {
	if len(s) >= len(prefix) && s[0] == '-' {
		return s[len(prefix):]
	}
	return s[:0]
}

borrowed_part :: proc(a: Allocator) -> int {
	s := strings.clone("--name", a)
	rest := after_prefix(s, "--")
	length := len(rest)
	copy := strings.clone(rest, a)
	delete(s, a)
	delete(copy, a)
	return length
}

static_part :: proc() -> string {
	return "abc"[1:]
}

element_of :: proc(nodes: []Node, i: int) -> ^Node {
	return &nodes[i]
}

borrowed_element :: proc(a: Allocator) {
	nodes := make([]Node, 3, a)
	if nodes == nil {
		return
	}
	n := element_of(nodes, 1)
	n.value = 1
	nodes[1].value += 1
	n.value = 2
	delete(nodes, a)
}

// Everything is from the same arena, so nothing has to be known about elements.
split :: proc(s: string, count: int, a: Allocator) -> []string {
	parts := make([]string, count, a)
	for i := 0; i < len(parts); i += 1 {
		parts[i] = strings.clone(s[i:], a)
	}
	return parts
}

in_arena :: proc(names: []string, a: Allocator) -> []Node {
	nodes := make([]Node, 2, a)
	if nodes == nil {
		return nil
	}
	nodes[0].name = strings.clone(names[0], a)
	nodes[1].next = &nodes[0]
	nodes[1].name = "static"
	return nodes
}

use_arena :: proc(names: []string, a: Allocator) {
	nodes := in_arena(names, a)
	if len(nodes) == 2 {
		n := &nodes[1]
		n.next.next = n
		nodes[0].name = nodes[1].name[1:]
		names := split(nodes[0].name, 3, a)
		tail := names[1:]
		tail[0] = "x"
		_ = count_names(tail)
	}
	free_all(a)
}

count_names :: proc(names: []string) -> (count: int) {
	for name in names[1:] {
		if name != "" {
			count += 1
		}
	}
	return
}

known_elements :: proc(name: string, a: Allocator) {
	names := make(Names, 3, a)
	if names == nil {
		return
	}
	names[0] = name
	names[1] = "x"
	copy := strings.clone(name, a)
	names[2] = copy
	_ = count_names(names)
	delete(copy, a)
	delete(names, a)
}

read_known_elements :: proc(name: string, n: ^Node, a: Allocator) -> int {
	names := make([]string, 2, a)
	defer delete(names, a)
	nodes := make([]Link, 2, a)
	defer delete(nodes, a)
	if names == nil || nodes == nil {
		return 0
	}
	names[0] = name
	nodes[1] = n
	p := &nodes[0]
	p^ = n.next
	total := len(names[0])
	if m := nodes[1]; m != nil {
		m.value += 1
	}
	for node in nodes {
		total += node.value
	}
	return total
}

slice_in_structure :: proc(table: ^Table, a: Allocator) {
	if table.sizes != nil {
		table.sizes[0] = 1
		sizes := table.sizes
		for size in sizes[:table.count] {
			table.count += size
		}
		delete(table.sizes, a)
	}
	table.sizes = nil
}

slice_of_slices :: proc(a: Allocator) {
	rows := make([][]int, 2, a)
	if rows == nil {
		return
	}
	row := make([]int, 2, a)
	rows[0] = row
	if len(row) > 0 {
		row[1] = 5
	}
	share(rows, a)
	rows[1] = rows[0][1:]
	rows[1][0] += 1
	free_all(a)
}

share :: proc(rows: [][]int, a: Allocator) {
}

owned_in_loop :: proc(xs: []int, a: Allocator) {
	rest := xs
	for len(rest) > 0 {
		rest[0] = 1
		rest = rest[1:]
	}
	delete(xs, a)
}

walk_owned :: proc(xs: []int, a: Allocator) {
	for i := 0; i < len(xs); i += 1 {
		xs[i] = 1
	}
	delete(xs, a)
}

find :: proc(xs: []Node, name: string) -> ^Node {
	for i := 0; i < len(xs); i += 1 {
		if n := &xs[i]; n.name != name {
			return n
		}
	}
	return nil
}

is_same_name :: proc(n: ^Node, name: string) -> bool {
	switch name {
	case n.name, "x":
		return true
	}
	return n.name[1:] == name
}

sizes := []int{1, 2, 3}

// The compiler can read the slice again after the call, but the call can't change it.
call_in_index :: proc(table: ^Table, live_table: ^Table, xs: []int, a: Allocator) -> int {
	ys := xs
	zs := xs[:sum(ys)]
	total := table.sizes[sum(xs):][0] + live_table.sizes[sum(live_table.sizes)] + sizes[sum(zs)]
	return total + ys[sum(ys[:])] + sum(ys[sum(xs):sum(xs)])
}

changed_copies :: proc(xs, other: []int) -> (total: int) {
	xs := xs
	from := 1
	for x in xs[1:] {
		total += x
		xs = other
	}
	for x in xs[from:] {
		total += x
		xs = other
	}
	for x in xs[:len(xs)] {
		total += x
		xs = other
	}
	return
}
