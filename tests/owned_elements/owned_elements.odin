#+feature dynamic-literals
package owned_elements

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Link :: struct {
	value: int,
	next:  ^Link,
}

Entry :: struct {
	key:     string,
	node:    ^Node,
	is_used: bool,
}

Pool :: struct {
	nodes: [dynamic]^Node,
	count: int,
}

look :: proc(n: ^Node) -> int {
	return n.value if n != nil else 0
}

sum :: proc(nodes: []^Node) -> int {
	total := 0
	for n in nodes {
		total += n.value
	}
	return total
}

find :: proc(nodes: []^Node, value: int) -> ^Node {
	for n in nodes {
		if n.value == value {
			return n
		}
	}
	return nil
}

// Every way to go through all elements.
destroy :: proc(nodes: [dynamic]^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
	delete(nodes)
}

destroy_slice :: proc(nodes: []^Node, a, b: Allocator) {
	for n, i in nodes {
		if i > 2 {
			free(n, a)
		} else {
			free(nodes[i], a)
		}
	}
	delete(nodes, b)
}

destroy_by_number :: proc(nodes: []^Node, a, b: Allocator) {
	defer delete(nodes, b)
	for i in 0 ..< len(nodes) {
		free(nodes[i], a)
	}
}

destroy_by_index :: proc(nodes: []^Node, a, b: Allocator) {
	for i := 0; i < len(nodes); i += 1 {
		free(nodes[i], a)
	}
	delete(nodes, b)
}

destroy_from_end :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	for len(nodes) > 0 {
		free(pop(nodes), a)
	}
}

destroy_by_reference :: proc(nodes: []^Node, a: Allocator) {
	for &n in nodes {
		free(n, a)
		n = nil
	}
}

destroy_strings :: proc(names: []string, a: Allocator) {
	for name in names {
		delete(name, a)
	}
	delete(names, a)
}

destroy_entries :: proc(entries: []Entry, a: Allocator) {
	for entry in entries {
		delete(entry.key, a)
		if entry.is_used {
			free(entry.node, a)
		}
	}
	delete(entries, a)
}

// It returns an error when an allocation fails, so the elements which were already made must be freed.
make_nodes :: proc(count: int, a: Allocator) -> (nodes: []^Node, err: runtime.Allocator_Error) {
	nodes = make([]^Node, count, a) or_return
	for &n, i in nodes {
		n, err = new(Node, a)
		if err != nil {
			for other in nodes[:i] {
				free(other, a)
			}
			delete(nodes, a)
			return nil, err
		}
	}
	return
}

clone_names :: proc(names: []string, a: Allocator) -> []string {
	res := make([]string, len(names), a)
	for name, i in names {
		if i < len(res) {
			res[i] = strings.clone(name, a) // UNPROVED: the contract of `strings.clone` is trusted
		}
	}
	return res
}

// All elements are zero.
make_empty :: proc(count: int, a: Allocator) -> []Entry {
	return make([]Entry, count, a)
}

build :: proc(count: int, a: Allocator) -> [dynamic]^Node {
	nodes := make([dynamic]^Node, a)
	for i in 0 ..< count {
		n := new(Node, a)
		if n == nil {
			break
		}
		n.value = i
		append(&nodes, n)
	}
	return nodes
}

use :: proc(a: Allocator) -> int {
	nodes := build(5, a)
	defer destroy(nodes, a)
	total := sum(nodes[:])
	for n in nodes {
		n.value += 1
		total += look(n)
	}
	if found := find(nodes[1:], 3); found != nil {
		found.value = 4
		total += found.value
	}
	if len(nodes) > 1 {
		nodes[0], nodes[1] = nodes[1], nodes[0]
		nodes[1].value = nodes[0].value
	}
	return total
}

replace :: proc(nodes: []^Node, i: int, n: ^Node, a: Allocator) -> ^Node {
	old := nodes[i]
	nodes[i] = n
	return old
}

swap :: proc(nodes: []^Node, i, j: int) {
	nodes[i], nodes[j] = nodes[j], nodes[i]
}

reverse :: proc(nodes: []^Node) {
	for i := 0; i < len(nodes) / 2; i += 1 {
		swap(nodes, i, len(nodes) - 1 - i)
	}
}

// A part of the array and its address are the same elements.
through_parts :: proc(nodes: []^Node, a: Allocator) {
	if len(nodes) < 4 {
		return
	}
	part := nodes[1:]
	inner := part[1:3]
	free(inner[1], a)
	p := &nodes[3]
	p^ = nil
	if part[2] == nil {
		free(part[2], a)
	}
}

take_last :: proc(pool: ^Pool, a: Allocator) -> ^Node {
	if n, ok := pop_safe(&pool.nodes); ok {
		pool.count -= 1
		return n
	}
	return nil
}

take_first :: proc(nodes: ^[dynamic]^Node, a: Allocator) -> (n: ^Node, ok: bool) {
	return pop_front_safe(nodes)
}

remove :: proc(nodes: ^[dynamic]^Node, i: int, a: Allocator) {
	n := nodes[i]
	ordered_remove(nodes, i)
	free(n, a)
}

remove_quickly :: proc(nodes: ^[dynamic]^Node, i: int, a: Allocator) {
	free(nodes[i], a)
	unordered_remove(nodes, i)
}

remove_two :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	if len(nodes) > 3 {
		free(nodes[1], a)
		free(nodes[2], a)
		remove_range(nodes, 1, 3)
	}
}

remove_matching :: proc(nodes: ^[dynamic]^Node, value: int, a: Allocator) {
	for i := 0; i < len(nodes); {
		if nodes[i].value == value {
			free(nodes[i], a)
			unordered_remove(nodes, i)
		} else {
			i += 1
		}
	}
}

// The kept elements are moved to the beginning.
filter :: proc(nodes: ^[dynamic]^Node, value: int, a: Allocator) {
	count := 0
	for n in nodes^ {
		if n.value == value {
			free(n, a)
		} else {
			nodes[count] = n
			count += 1
		}
	}
	resize(nodes, count)
}

insert :: proc(nodes: ^[dynamic]^Node, i: int, n, m: ^Node, a: Allocator) {
	if i < 0 || i > len(nodes) {
		free(n, a)
		free(m, a)
		return
	}
	if ok, _ := inject_at(nodes, i, n, m); !ok {
		free(n, a)
		free(m, a)
	}
}

// The gap is filled with `nil`.
insert_far :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	if ok, _ := inject_at(nodes, len(nodes) + 3, n); !ok {
		free(n, a)
	}
	if ok, _ := assign_at(nodes, 100, nil); ok {
		append_nothing(nodes)
	}
}

change :: proc(nodes: ^[dynamic]^Node, n: ^Node, a: Allocator) {
	if len(nodes) > 1 {
		free(nodes[1], a)
		nodes[1] = nil
	}
	if ok, _ := assign_at(nodes, 1, n); !ok {
		free(n, a)
	}
	reserve(nodes, 10)
	resize(nodes, len(nodes) + 5)
	shrink(nodes)
}

// `append` can fail, the node then isn't in the array.
add :: proc(nodes: ^[dynamic]^Node, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	if count := append(nodes, n); count == 0 {
		free(n, a)
	}
}

literal :: proc(a: Allocator) -> int {
	context.allocator = a
	nodes := [dynamic]^Node{new(Node), new(Node)}
	total := 0
	for n in nodes {
		total += look(n)
	}
	for n in nodes {
		free(n, a)
	}
	delete(nodes)
	return total
}

set_entry :: proc(entries: []Entry, i: int, name: string, a: Allocator) {
	entry := &entries[i]
	if entry.is_used {
		free(entry.node, a)
	}
	delete(entry.key, a)
	entry.key = strings.clone(name, a)
	entry.node = new(Node, a)
	entry.is_used = entry.node != nil
}

only_a_part :: proc(nodes: []^Node, count: int, a: Allocator) {
	for i := count; i < len(nodes); i += 1 {
		free(nodes[i], a)
	}
}

two_parts :: proc(nodes: []^Node, count: int, a: Allocator) {
	if 0 <= count && count <= len(nodes) {
		only_a_part(nodes, count, a)
	}
}

// The body can be weaker than what is known.
weaker :: proc(nodes: []^Node, a: Allocator) {
	destroy_maybe(nodes, a)
}

destroy_maybe :: proc(nodes: []^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
}

from_pool :: proc(pool: ^Pool, a: Allocator) -> ^Node {
	return find(pool.nodes[:], pool.count)
}

use_pool :: proc(pool: ^Pool, a: Allocator) {
	if n := from_pool(pool, a); n != nil {
		n.value += 1
	}
	if len(pool.nodes) > 0 {
		pool.nodes[0].value = 1
	}
}

lists :: proc(heads: []^Link, a: Allocator) {
	for head, i in heads {
		n := new(Link, a)
		if n != nil {
			n.next = head
			heads[i] = n
		}
	}
}

reset :: proc(nodes: []^Node, a, b: Allocator) {
	free_all(b)
	for n in nodes {
		free(n, a)
	}
}
