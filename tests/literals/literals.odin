package literals

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

Person :: struct {
	name:    string,
	friends: []string,
	best:    ^Node,
}

Two :: struct {
	x, y: ^Node,
}

Vector :: struct {
	x, y: int,
}

Nested :: struct {
	two:   Two,
	names: [2]string,
	nodes: [2]Node,
	where_: Vector,
}

Base :: struct {
	id: int,
}

Derived :: struct {
	using base: Base,
	node:       ^Node,
}

// The exported definition has only the number of fields.
Large :: struct {
	f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15: int,
	node:                                                                 ^Node,
	two:                                                                  Two,
}

push :: proc(first: ^Node, value: int, a: Allocator) -> ^Node {
	n := new(Node, a)
	if n == nil {
		return first
	}
	n^ = Node{next = first, value = value}
	return n
}

push_without_type :: proc(first: ^Node, value: int, a: Allocator) -> ^Node {
	n, err := new(Node, a)
	if err != nil {
		return first
	}
	n^ = {first, value}
	return n
}

// Other fields are zero, so the list ends here.
single :: proc(n: ^Node) {
	n^ = {value = 1}
}

clear_node :: proc(n: ^Node) {
	n^ = {}
}

// The literal is evaluated before it's stored.
swap :: proc(t: ^Two) {
	t^ = {x = t.y, y = t.x}
}

free_swapped :: proc(x, y: ^Node, a, b: Allocator) {
	t := Two{x, y}
	t = {t.y, t.x}
	free(t.x, b)
	free(t.y, a)
}

// Fields are evaluated in the order in which they are written.
order :: proc(p: ^Node, a: Allocator) -> int {
	v := Vector{y = p.value, x = free_node(p, a)}
	return v.x + v.y
}

free_node :: proc(p: ^Node, a: Allocator) -> int {
	free(p, a)
	return 1
}

two_results :: proc(ok: bool) -> (node: Node, is_set: bool) {
	if !ok {
		return {}, false
	}
	return {value = 1}, true
}

// The call has two results.
three_results :: proc() -> (node: Node, is_set: bool, two: Two) {
	return two_results(true), {}
}

named_result :: proc(n: ^Node) -> (result: Two) {
	result = {}
	return {y = n}
}

use_results :: proc(p: ^Node, a: Allocator) {
	p^ = {}
	named := named_result(p)
	if named.y != nil {
		named.y.value = 1
	}
	n, _ := two_results(true)
	_, _, t := three_results()
	free(p, a)
	if n.next != nil || t.x != nil || named.x != nil {
		p.value = 1 // never happens
	}
}

greet :: proc(person: Person, a: Allocator) -> string {
	for friend in person.friends {
		_ = strings.clone(friend, a) // UNPROVED: the contract of `strings.clone` is trusted
	}
	return strings.clone(person.name, a)
}

arguments :: proc(n: ^Node, friends: []string, a: Allocator) {
	_ = greet({}, a)
	_ = greet({name = "Eve"}, a)
	_ = greet({"Eve", friends, n}, a)
	_ = greet(a = a, person = Person{name = "Eve", friends = friends})
	add(vectors = {{1, 2}, {x = 3}}, scale = {y = 1})
	add({}, {})
	number({}, {})
}

add :: proc(vectors: []Vector, scale: Vector) {
	for v in vectors {
		_ = v.x + scale.y
	}
}

number :: proc(x: int, name: string) {
}

nested :: proc(x: ^Node, name: string, a: Allocator) -> Nested {
	n := Nested {
		two    = {y = x},
		names  = {0 = name, 1 = "static"},
		nodes  = {{value = 1}, {next = x}},
		where_ = {1, 2},
	}
	_ = strings.clone(n.names[0], a)
	if n.nodes[1].next != nil {
		n.nodes[1].next.value = 1
	}
	return n
}

embedded :: proc(n: ^Node, a: Allocator) {
	d := Derived{base = {id = 1}, node = n}
	free(d.node, a)
}

large :: proc(n: ^Node, a: Allocator) {
	l := Large{f3 = 1, node = n, two = {x = n}}
	l.two.x.value = 2
	free(l.node, a)
	if l.two.y != nil {
		n.value = 1 // never happens
	}
	m := Large{f3 = 1}
	if m.node != nil {
		n.value = 1 // never happens
	}
}

in_arena :: proc(name: string, a: Allocator) {
	p, _ := new(Person, a)
	n, _ := new(Node, a)
	if p == nil || n == nil {
		return
	}
	insert(n, a)
	p^ = {name = strings.clone(name, a), best = n}
	insert_person(p, a)
	p^ = Person{best = p.best, name = "static"}
	if p.best != nil {
		p.best^ = {next = n}
	}
	free_all(a)
}

insert :: proc(n: ^Node, a: Allocator) {
}

insert_person :: proc(p: ^Person, a: Allocator) {
}

// A zero value can have any type.
zeros :: proc(a: Allocator) {
	p: ^Node = {}
	name: string = {}
	names: []string = {}
	typed := []string{}
	number: int = {}
	is_set: bool = {}
	free(p, a)
	delete(name, a)
	delete(names, a)
	delete(typed, a)
	p, name = {}, {}
	free(p, a)
	if is_set || number != 0 {
		p.value = 1 // never happens
	}
}

operators :: proc(v: [2]int) -> bool {
	v := v + {1, 2}
	v -= {1, 2}
	switch number := 1; number {
	case ({}):
		return false
	}
	switch v[0] {
	case {} ..= 2:
		return true
	}
	return v == {3, 4} || {5, 6} == v || Vector{1, 2}.x == 1
}

elements :: proc(nodes: []Node, n: ^Node) {
	for i in 0 ..< len(nodes) {
		nodes[i] = {value = i}
	}
	array := [3]Node{0 = {value = 1}, 1 ..= 2 = {next = n}}
	array[0] = {next = n}
	for node in array {
		if node.next != nil {
			node.next.value += 1
		}
	}
}
