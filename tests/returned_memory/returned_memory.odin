package returned_memory

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

Buffer :: struct {
	bytes: [dynamic]u8,
}

View :: struct {
	bytes: []u8,
	name:  string,
}

write :: proc(b: ^Buffer, s: string) {
	append(&b.bytes, s)
}

add_name :: proc(b: ^Buffer, name: string) -> string {
	start := len(b.bytes)
	write(b, name)
	return string(b.bytes[start:])
}

use_names :: proc() -> int {
	b: Buffer
	defer delete(b.bytes)
	name := add_name(&b, "Eva")
	count := len(name)
	if name == "Eva" {
		count += 1
	}
	other := add_name(&b, "Adam")
	return count + int(other[0])
}

to_arena :: proc(name: string, a: Allocator) -> string {
	b := Buffer{make([dynamic]u8, a)}
	return add_name(&b, name)
}

pass_on :: proc(b: ^Buffer) -> string {
	add_name(b, "x")
	return add_name(b, "y")
}

get_or_insert :: proc(list: ^List, value: int, a: Allocator) -> ^Node {
	for n := list.first; n != nil; n = n.next {
		if n.value == value {
			return n
		}
	}
	n := new(Node, a)
	if n == nil {
		return nil
	}
	n.value, n.next = value, list.first
	list.first = n
	return n
}

// Unlike with `via list` the result can't be the structure itself.
get_node :: proc(list: ^List, value: int, a: Allocator) -> ^Node {
	first := list.first
	for n := first; n != nil; n = n.next {
		if n.value == value {
			return n
		}
	}
	return nil
}

count_values :: proc(values: []int, a: Allocator) {
	list: List
	defer destroy(&list, a)
	for value in values {
		n := get_or_insert(&list, value, a)
		if n != nil {
			n.value += 1
		}
	}
	last := get_node(&list, 5, a)
	for n := last; n != nil; n = n.next {
		n.value = 0
	}
}

destroy :: proc(list: ^List, a: Allocator) {
	for list.first != nil {
		n := list.first
		list.first = n.next
		free(n, a)
	}
}

two_nodes :: proc(a: Allocator) -> (first, last: ^Node) {
	last = new(Node, a)
	if last == nil {
		return
	}
	first = new(Node, a)
	if first == nil {
		return last, last
	}
	first.next = last
	return
}

use_two_nodes :: proc(a: Allocator) {
	first, last := two_nodes(a)
	if last != nil {
		last.value = 1
	}
	destroy_nodes(first, a)
}

destroy_nodes :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

// `middle` refers to `end`, which refers to `nodes`.
three_nodes :: proc(a: Allocator) -> (nodes, middle, end: ^Node) {
	nodes, end = two_nodes(a)
	middle = end
	return
}

create :: proc(a: Allocator) -> (n: ^Node, value: ^int, ok: bool) {
	n = new(Node, a)
	if n == nil {
		return nil, nil, false
	}
	return n, &n.value, true
}

use_created :: proc(a: Allocator) {
	n, value, ok := create(a)
	if ok {
		value^ = 1
		free(n, a)
	}
}

// A part of the structure is owned, the rest is only live.
pick :: proc(view: View, get_name: bool) -> string {
	return view.name if get_name else string(view.bytes)
}

use_pick :: proc(name: string, a: Allocator) -> int {
	bytes := make([]u8, 3, a)
	res := pick({bytes, name}, true)
	count := len(res) + (1 if res == "x" else 0)
	delete(bytes, a)
	return count
}


find_words :: proc(s: string, a: Allocator) -> (words: []string, first: string) {
	words = make([]string, 2, a)
	if len(words) == 0 {
		return
	}
	words[0] = s
	return words, words[0]
}

use_words :: proc(s: string, a: Allocator) -> int {
	words, first := find_words(s, a)
	count := 1 if first == "x" else 0
	delete(words, a)
	return count
}

// Names are in the arena.
find_name :: proc(list: ^List, a, names: Allocator) -> string {
	first := list.first
	if first == nil {
		return ""
	}
	return first.name
}

use_find_name :: proc(list: ^List, a, names: Allocator) -> int {
	name := find_name(list, a, names)
	return 1 if name == "x" else 0
}

make_buffer :: proc(a: Allocator) -> (b: Buffer, start: ^u8) {
	b.bytes = make([dynamic]u8, 4, a)
	if len(b.bytes) > 0 {
		start = &b.bytes[0]
	}
	return
}
