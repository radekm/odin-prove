package iterators_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

next_char :: proc(rest: ^string) -> (res: string, ok: bool) {
	s := rest^
	if len(s) == 0 {
		return
	}
	rest^ = s[1:]
	return s[:1], true
}

no_invariant :: proc(s: string) {
	rest := s
	for _ in next_char(&rest) { // ERROR: `next_char` needs live memory in `rest^`
	}
}

freed_source :: proc(s: string, a: Allocator) {
	rest := s
	for c in next_char(&rest) {
		if c == "." {
			delete(s, a) // ERROR: `delete(s, a)` needs `owns s from a`, which isn't proved
		}
	}
}

freed_after_loop :: proc(s: string, a: Allocator) -> bool {
	rest, last := s, ""
	for c in next_char(&rest) {
		last = c
		break
	}
	delete(s, a)
	return last == "." // ERROR: `last` isn't proved to be in live memory
}

pop :: proc(list: ^List, a: Allocator) -> (n: ^Node, ok: bool) {
	n = list.first
	if n == nil {
		return nil, false
	}
	list.first = n.next
	return n, true
}

lost_list :: proc(list: ^List, a: Allocator) {
	for n in pop(list, a) { // ERROR: `pop` requires `owns list and nodes(list.first, a)`
		free(n, a)
	}
}

freed_twice :: proc(list: ^List, a: Allocator) {
	for n in pop(list, a) { // ERROR: invariant `owns list and nodes(list.first, a)` must hold after each iteration
		free(n, a)
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
	}
}

// The element must be freed in the same iteration.
kept :: proc(list: ^List, a: Allocator) {
	last: ^Node
	for n in pop(list, a) { // ERROR: invariant `owns list and nodes(list.first, a)` must hold after each iteration
		if last != nil {
			free(last, a) // ERROR: `free(last, a)` needs `owns last from a`, which isn't proved
		}
		last = n
	}
}

read :: proc(n: ^Node) -> (value: int, ok: bool) {
	return n.value, n.value > 0
}

// The argument is evaluated before each iteration.
freed_argument :: proc(n: ^Node, a: Allocator) {
	for value in read(n) { // ERROR: invariant `owns n from a and n.next == nil` must hold after each iteration
		if value == 5 {
			free(n, a)
		}
	}
}

changed_argument :: proc(n: ^Node) {
	n := n
	for _ in read(n) { // ERROR: `read` needs live memory in `n`
		n = n.next
	}
}

step :: proc(list: ^List, value: int) -> (count: int, ok: bool) {
	list.count += 1
	return list.count, list.count < 3
}

// The call in the header changes `list.count` too.
changed_by_iterator :: proc(n: ^Node, a: Allocator) {
	free(n, a)
	list: List // `count` is zero only before the first iteration
	for _ in step(&list, 0 if list.count == 0 else n.value) { // ERROR: `n.value` isn't proved to be in live memory
	}
}

reset :: proc(count: int, a: Allocator) -> (n: ^Node, ok: bool) {
	free_all(a)
	n = new(Node, a)
	return n, n != nil && count > 0
}

used_after_reset :: proc(a: Allocator) {
	last: ^Node
	count := 3
	for n in reset(count, a) {
		count -= 1
		if last != nil {
			last.value += 1 // ERROR: `last.value` isn't proved to be in live memory
		}
		last = n
	}
}

used_after_loop :: proc(a: Allocator) {
	last: ^Node
	for n in reset(2, a) {
		last = n
		n.value = 1
		break
	}
	free_all(a)
	if last != nil {
		last.value += 1 // ERROR: `last.value` isn't proved to be in live memory
	}
}

// The loop can end without `break`.
used_after_last :: proc(s: string, a: Allocator) -> bool {
	rest := s
	for _ in next_char(&rest) {
	}
	delete(s, a)
	return s == "." // ERROR: `s` isn't proved to be in live memory
}

rows :: proc(count: ^int, xs: []^Node) -> (res: []^Node, ok: bool) #optional_ok {
	count^ += 1
	return xs, count^ < 3
}

// `row` is the slice, not its element.
freed_rows :: proc(nodes: []^Node, a: Allocator) {
	count := 0
	for row in rows(&count, nodes) {
		if len(row) > 0 {
			free(row[0], a) // ERROR: `free(row[0], a)` needs `owns ? from a`, which isn't proved
		}
	}
}

without_contract :: proc() -> (x, y, z: int, ok: bool) {
	return
}

use_without_contract :: proc() {
	for _, _, _ in without_contract() { // ERROR: `without_contract` has no contract
	}
}

mentioned :: proc(s: string) {
	rest := s
	for c in next_char(&rest) {
		_ = c
	}
}
