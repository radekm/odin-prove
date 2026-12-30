package arrays

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

COUNT :: 4
WEEKEND :: [2]string{"Saturday", "Sunday"}
Vector :: [3]f32
Numbers :: [COUNT]int

Node :: struct {
	value:    int,
	next:     ^Node,
	name:     string,
	children: [2]^Node,
}

Buffer :: struct {
	bytes: [64]u8,
	used:  int,
	next:  ^Buffer,
}

months := [3]string{"January", "February", "March"}
primes := [?]int{2, 3, 5, 7}
rows := [2][]string{{"a", "b"}, {"c"}}
cache: [16]^Node
counter: int

month_name :: proc(i: int) -> string {
	return months[i]
}

weekend :: proc() -> string {
	days := WEEKEND
	for day, i in days {
		if i == 1 && day != "" {
			return day
		}
	}
	return WEEKEND[0]
}

sum_primes :: proc() -> int {
	total := 0
	for prime in primes {
		total += prime
	}
	for i in 0 ..< len(primes) {
		total += primes[i]
	}
	for name in rows[0] {
		total += len(name)
	}
	return total
}

change_globals :: proc() {
	primes[0] = 1
	for &prime in primes {
		prime += 1
	}
	months[1] = "Feb"
	set_all(primes[1:], 0)
	node := cache[3]
	if node != nil {
		node.value = 1
		cache[4] = node.next
	}
}

vectors :: proc(a, b: Vector) -> Vector {
	c := a * 2 + b
	c -= 1
	c[0], c[1] = c[1], c[0]
	d: Vector = 3
	if c == d || -c != a {
		return d
	}
	return c
}

literals :: proc(name: string) -> int {
	xs := [COUNT]int{0 = 1, 2 ..= 3 = 5}
	ys := Numbers{1, 2, 3, 4}
	grid := [2][3]int{[3]int{1, 2, 3}, [3]int{4, 5, 6}}
	names := [?]string{name, "x", WEEKEND[1]}
	total := xs[0] + ys[1] + len(names[0]) + len(names)
	for row in grid {
		for x in row {
			total += x
		}
	}
	return total
}

set_all :: proc(xs: []int, value: int) {
	for &x in xs {
		x = value
	}
}

fill_local :: proc(n: int) -> int {
	buffer: [128]int
	set_all(buffer[:], 1)
	set_all(buffer[n:], 2)
	first := &buffer[0]
	first^ += 1
	part := buffer[:n]
	total := 0
	for x, i in part {
		total += x * i
		buffer[i] = 0
	}
	return total + buffer[n]
}

last :: proc(xs: ^[COUNT]int) -> ^int {
	return &xs[len(xs) - 1]
}

sum_pointed :: proc(xs: ^[COUNT]int) -> (total: int) {
	for x in xs {
		total += x
	}
	for &x in xs {
		x = 0
	}
	total += len(xs[1:])
	return
}

pointed_local :: proc() -> int {
	xs: [COUNT]int
	last(&xs)^ = 5
	return sum_pointed(&xs) + xs[3]
}

add_bytes :: proc(buffer: ^Buffer, bytes: []u8) {
	for byte in bytes {
		if buffer.used == len(buffer.bytes) {
			break
		}
		buffer.bytes[buffer.used] = byte
		buffer.used += 1
	}
}

use_buffer :: proc(bytes: []u8, a: Allocator) {
	buffer := new(Buffer, a)
	if buffer == nil {
		return
	}
	add_bytes(buffer, bytes)
	add_bytes(buffer, buffer.bytes[:buffer.used])
	buffer.bytes[1] = 1
	free(buffer, a)
}

allocate_arrays :: proc(a: Allocator) {
	xs := new([COUNT]int, a)
	if xs != nil {
		xs[1] = 1
		_ = sum_pointed(xs)
		free(xs, a)
	}
	pairs := make([][2]int, 3, a)
	for &pair in pairs {
		pair[0] = 1
		pair[1] += pair[0]
	}
	for pair, i in pairs {
		_ = pair[0] + i
	}
	delete(pairs, a)
}

// The result of the call is read, not the variable.
by_value :: proc(xs: Numbers) -> Numbers {
	xs := xs
	xs[0] = 5
	return xs
}

copies :: proc() -> int {
	xs := Numbers{1, 2, 3, 4}
	ys := by_value(xs)
	total := by_value(ys)[1]
	for x in by_value(ys) {
		total += x
	}
	return total + ys[0]
}

first_name :: proc(names: [2]string) -> string {
	for name in names {
		if name != "" {
			return name
		}
	}
	return names[1]
}

pass_names :: proc(name: string, a: Allocator) -> int {
	copy := strings.clone(name, a) // UNPROVED: the contract of `strings.clone` is trusted
	names := [2]string{copy, "x"}
	first := first_name(names)
	length := len(first)
	_ = first_name([2]string{name, name})
	if first == name {
		length += 1
	}
	delete(copy, a)
	return length
}

// The loop stores only static data, which doesn't change what is known about pointers.
store_static_names :: proc(name: string) -> int {
	names: [3]string
	names[0] = name
	for &x in names {
		if x == "" {
			x = "static"
		}
	}
	return total_length(names[:])
}

total_length :: proc(names: []string) -> (total: int) {
	for name in names {
		total += len(name)
	}
	return
}

build_tree :: proc(depth: int, a: Allocator) -> ^Node {
	n := new(Node, a)
	if n == nil || depth == 0 {
		return n
	}
	for i in 0 ..< len(n.children) {
		n.children[i] = build_tree(depth - 1, a)
	}
	for &child in n.children {
		if child == nil {
			child = n
		}
	}
	return n
}

count_nodes :: proc(n: ^Node) -> int {
	if n == nil {
		return 0
	}
	total := 1
	for child in n.children {
		total += count_nodes(child)
	}
	return total
}

use_tree :: proc(a: Allocator) {
	root := build_tree(3, a)
	if root == nil {
		return
	}
	_ = count_nodes(root)
	children := root.children
	if child := children[1]; child != nil {
		child.value = 1
		child.children = children
		child.children[0] = root
	}
	free_all(a)
}

borrowed_child :: proc(a: Allocator) {
	first := new(Node, a)
	n := new(Node, a)
	if first == nil || n == nil {
		return
	}
	n.children[0] = first
	child := find_child(n, 1)
	if child != nil {
		child.value += 1
	}
	free(n, a)
	free(first, a)
}

find_child :: proc(n: ^Node, value: int) -> ^Node {
	for child, i in n.children {
		if child != nil && child.value == value && i > 0 {
			return child
		}
	}
	return nil
}

intervals :: proc(xs: []int, n: ^Node) -> int {
	total := 0
	for i in 0 ..< len(xs) {
		total += xs[i]
	}
	for i, j in 1 ..= n.value {
		total += i * j
	}
	for _ in 0 ..= 3 {
		total += 1
	}
	outer: for i in 1 ..= 255 {
		for j in 0 ..< i {
			if j == 2 {
				continue outer
			}
			total += i
		}
	}
	return total
}

free_in_loop :: proc(n: ^Node, count: int, a: Allocator) {
	n := n
	for _ in 0 ..< count {
		if n == nil {
			break
		}
		next := n.next
		free(n, a)
		n = next
	}
}

indices :: proc(xs: []int, names: []string) -> int {
	total := 0
	for _, i in xs {
		total += i
	}
	for name, i in names {
		if i < len(xs) {
			total += xs[i] + len(name)
		}
	}
	return total
}

change_nodes :: proc(nodes: []Node, a: Allocator) {
	for &n, i in nodes {
		n.value = i
		n.name = strings.clone(n.name, a)
		n.next = &n
		n.children[1] = &nodes[0]
		p := &n.value
		p^ += 1
	}
}

owned_elements :: proc(xs: []int, a: Allocator) {
	for &x in xs {
		x = 1
	}
	delete(xs, a)
}

unrolled :: proc(xs: [4]int) -> (total: int) {
	#unroll(2) for x, i in xs {
		total += x * i
	}
	#unroll for i in 0 ..< 4 {
		total += xs[i]
	}
	return
}

only_indices :: proc(xs: [4]string) -> (total: int) {
	for _, i in xs {
		total += i
	}
	for &_ in total_names {
		total += 1
	}
	return
}

total_names: [2]string

// Nothing is known about the owned nodes when they are read, but the names are still live.
copied_elements :: proc(name: string, a: Allocator) -> string {
	nodes: [2]Node
	next := new(Node, a)
	nodes[1] = {name = name, next = next}
	for n in nodes {
		if n.name == "x" {
			break
		}
	}
	free(next, a)
	n := nodes[0]
	return n.name
}
