package returned_memory_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	other: ^Node,
}

Pair :: struct {
	x, y: ^Node,
}

Buffer :: struct {
	bytes: [dynamic]u8,
}

add_name :: proc(b: ^Buffer, name: string) -> string {
	start := len(b.bytes)
	append(&b.bytes, name)
	return string(b.bytes[start:])
}

bad_after_growth :: proc(b: ^Buffer) -> u8 {
	name := add_name(b, "Eva")
	other := add_name(b, "Adam")
	_ = other
	return name[0] // ERROR: `name[0]` isn't proved to be in live memory
}

bad_after_delete :: proc(a: Allocator) -> u8 {
	b := Buffer{make([dynamic]u8, a)}
	name := add_name(&b, "Eva")
	delete(b.bytes)
	return name[0] // ERROR: `name[0]` isn't proved to be in live memory
}

bad_result :: proc(a: Allocator) -> string {
	b := Buffer{make([dynamic]u8, a)}
	defer delete(b.bytes)
	return add_name(&b, "Eva") // ERROR: `bad_result` ensures `return in a`, but
}

// It isn't a part of the buffer.
bad_other_source :: proc(b: ^Buffer, name: string) -> string {
	return name // ERROR: `bad_other_source` ensures `return via b.bytes`, but it isn't proved
}

// The text was in the old block.
bad_before_growth :: proc(b: ^Buffer) -> string {
	res := string(b.bytes[:])
	append(&b.bytes, 1)
	return res // ERROR: `bad_before_growth` ensures `return via b.bytes`, but
}

bad_wrong_list :: proc(p, q: ^Node, a: Allocator) -> ^Node {
	return q // ERROR: it can be in memory which no `ensures` returns in `p`: `nodes(q, a)`
}

// Both nodes are in one predicate, but not in the contract.
bad_split_pair :: proc(p, q: ^Node, a: Allocator) -> ^Node {
	return q // ERROR: it can be in memory which no `ensures` returns in `p`: `owns q from a`
}

pair_part :: proc(p, q: ^Node, a: Allocator) -> ^Node {
	return q
}

// The result is known to be only in the predicate, even though its first argument is `nil`.
bad_nil_argument :: proc(q: ^Node, a: Allocator) {
	n := pair_part(nil, q, a)
	free(q, a)
	if n != nil {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
}

// The node isn't returned to the caller.
bad_lost :: proc(list: ^List, a: Allocator) -> ^Node {
	n := new(Node, a)
	return n // ERROR: it can be in memory which no `ensures` returns in `list`
}

// The result refers to a freed node.
bad_dangling :: proc(list: ^List, a: Allocator) -> ^List {
	free(list.first, a)
	return list // ERROR: `bad_dangling` ensures `return via list`, but `list.first` isn't proved to be in live memory
}

get :: proc(list: ^List, a: Allocator) -> ^Node {
	return list.first
}

bad_free :: proc(list: ^List, a: Allocator) {
	n := get(list, a)
	free(n, a) // ERROR: `free(n, a)` needs `owns n from a`
}

bad_store :: proc(list: ^List, a: Allocator) {
	n := get(list, a)
	if n != nil {
		n.next = nil // ERROR: `n.next` is in memory which is only borrowed
	}
}

bad_after_change :: proc(list: ^List, a: Allocator) {
	n := get(list, a)
	list.first = list.first
	if n != nil {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
}

create :: proc(a: Allocator) -> (n: ^Node, value: ^int, ok: bool) {
	n = new(Node, a)
	if n == nil {
		return nil, nil, false
	}
	return n, &n.value, true
}

bad_created :: proc(a: Allocator) {
	n, value, ok := create(a)
	if ok {
		free(n, a)
		value^ = 1 // ERROR: `value^` isn't proved to be in live memory
	}
}

View :: struct {
	bytes: []u8,
	name:  string,
}

pick :: proc(view: View, get_name: bool) -> string {
	return view.name if get_name else string(view.bytes)
}

bad_pick :: proc(name: string, a: Allocator) -> int {
	bytes := make([]u8, 3, a)
	res := pick({bytes, name}, false)
	delete(bytes, a)
	return 1 if res == "x" else 0 // ERROR: `res` isn't proved to be in live memory
}

bad_pick_name :: proc(bytes: []u8, name: string, a: Allocator) -> int {
	res := pick({bytes, name}, true)
	delete(name, a)
	return 1 if res == "x" else 0 // ERROR: `res` isn't proved to be in live memory
}

first_word :: proc(s: string, a: Allocator) -> (words: []string, first: string) {
	words = make([]string, 2, a)
	return words, s if len(words) > 0 else ""
}

bad_word :: proc(s: string, a, b: Allocator) -> int {
	words, first := first_word(s, a)
	delete(s, b)
	delete(words, a)
	return 1 if first == "x" else 0 // ERROR: `first` isn't proved to be in live memory
}

find_shared :: proc(n: ^Node, a: Allocator) -> ^Node {
	return n.next if n != nil else nil
}

bad_shared :: proc(a: Allocator) {
	n := new(Node, a)
	found := find_shared(n, a)
	free_all(a)
	if found != nil {
		found.value = 1 // ERROR: `found.value` isn't proved to be in live memory
	}
}

chain :: proc(a: Allocator) -> (nodes, middle, end: ^Node) {
	nodes = new(Node, a)
	return nodes, nodes, nodes
}

bad_chain :: proc(a: Allocator) {
	nodes, middle, end := chain(a)
	free(nodes, a)
	if middle != nil {
		middle.value = 1 // ERROR: `middle.value` isn't proved to be in live memory
	}
	_ = end
}

bad_order :: proc(list: ^List, a: Allocator) -> ^Node {
	return list.first
}

// Nothing is known about the text.
bad_unknown :: proc(rest: ^string) -> string {
	return rest^ // ERROR: `bad_unknown` ensures `return via rest`, but
}

pick_other :: proc(xs: [2]string, other: string, a: Allocator) -> string {
	return other
}

// Elements of the array aren't in the arena here, because it has none, but the result is.
bad_zero_array :: proc(a: Allocator) -> int {
	s := string(make([]u8, 2, a))
	xs: [2]string
	res := pick_other(xs, s, a)
	free_all(a)
	return 1 if res == "x" else 0 // ERROR: `res` isn't proved to be in live memory
}

get_name :: proc(view: ^View, a: Allocator) -> string {
	return view.name
}

bad_reset :: proc(a: Allocator) -> int {
	view: View
	view.name = string(make([]u8, 2, a))
	res := get_name(&view, a)
	free_all(a)
	return 1 if res == "x" else 0 // ERROR: `res` isn't proved to be in live memory
}
