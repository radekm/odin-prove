package live_values_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

Matcher :: struct {
	haystack: string,
	pattern:  string,
	captures: [2]string,
}

Cursor :: struct {
	node: ^Node,
}

next_char :: proc(rest: ^string) -> string {
	s := rest^
	if len(s) == 0 {
		return ""
	}
	rest^ = s[1:]
	return s[:1]
}

only_requires :: proc(rest: ^string) {
}

advance :: proc(cursor: ^Cursor) -> ^Node {
	return cursor.node
}

next_match :: proc(matcher: ^Matcher) -> string {
	return matcher.haystack
}

split :: proc(left, right: ^string) -> string {
	return next_char(left)
}

with_owned :: proc(cursor: ^Cursor, n: ^Node, a: Allocator) {
}

with_arena :: proc(cursor: ^Cursor, a: Allocator) {
}

look :: proc(s: string) {
}

bad_after_free :: proc(s: string, a: Allocator) {
	rest := s
	c := next_char(&rest)
	delete(s, a)
	if c == "x" { // ERROR: `c` isn't proved to be in live memory
		return
	}
}

bad_rest_after_free :: proc(s: string, a: Allocator) {
	rest := s
	next_char(&rest)
	delete(s, a)
	look(rest) // ERROR: `look` needs live memory in `s`
}

bad_freed_between :: proc(s: string, a: Allocator) {
	rest := s
	next_char(&rest)
	delete(s, a)
	next_char(&rest) // ERROR: `next_char` needs live memory in `rest^`
}

bad_dead_argument :: proc(s: string, a: Allocator) {
	rest := s
	delete(s, a)
	next_char(&rest) // ERROR: `next_char` needs live memory in `rest^`
}

bad_unknown_after_requires :: proc(s: string) {
	rest := s
	only_requires(&rest)
	look(rest) // ERROR: `look` needs live memory in `s`
}

bad_result_is_owned :: proc(cursor: ^Cursor, a: Allocator) {
	free(cursor.node, a) // ERROR: needs `owns cursor.node from a`, which isn't proved
}

bad_store :: proc(cursor: ^Cursor) {
	cursor.node.next = nil // ERROR: `cursor.node.next` is in memory which the caller only keeps live
}

bad_replaced :: proc(cursor: ^Cursor, other: ^Node) {
	cursor.node = other
} // ERROR: `bad_replaced` ensures `cursor^ via old(cursor^)`

bad_replaced_in_struct :: proc(matcher: ^Matcher, other: string) {
	matcher.captures[1] = other
} // ERROR: `bad_replaced_in_struct` ensures `matcher^ via old(matcher^)`

bad_local :: proc(cursor: ^Cursor) {
	n: Node
	cursor.node = &n
} // ERROR: `bad_local` ensures `owns cursor and live cursor^`

swap :: proc(left, right: ^string) {
	left^, right^ = right^, left^
}

bad_source :: proc(left, right: ^string) -> string {
	return next_char(right) // ERROR: `bad_source` ensures `return via old(left^)`
}

bad_swapped :: proc(left, right: ^string) {
	left^, right^ = right^, left^
} // ERROR: `bad_swapped` ensures `left^ via old(left^) and right^ via old(right^)`

// Nothing says from which variable the new value is.
bad_after_swap :: proc(left, right: string, a: Allocator) {
	left_rest, right_rest := left, right
	swap(&left_rest, &right_rest)
	delete(left, a)
	look(left_rest) // ERROR: `look` needs live memory in `s`
}

// The new value isn't from the old one, even though the caller keeps both of them live.
bad_new_value :: proc(rest: ^string, other: string) -> string {
	rest^ = other
	return rest^ // ERROR: `bad_new_value` ensures `owns rest and return via old(rest^)`
}

bad_borrowed_by_owned :: proc(first: ^Node, a: Allocator) {
	cursor := Cursor{first}
	with_owned(&cursor, first, a) // ERROR: `with_owned` needs live memory in `cursor^`
}

bad_reset_by_call :: proc(first: ^Node, a: Allocator) {
	cursor := Cursor{first}
	with_arena(&cursor, a) // ERROR: `with_arena` needs live memory in `cursor^`
}

bad_after_change :: proc(first: ^Node) {
	cursor := Cursor{first}
	n := advance(&cursor)
	first.next = nil
	if n != nil {
		n.value = 1 // ERROR: `n.value` isn't proved to be in live memory
	}
}

bad_store_to_result :: proc(first: ^Node) {
	cursor := Cursor{first}
	n := advance(&cursor)
	if n != nil {
		n.next = nil // ERROR: `n.next` is in memory which is only borrowed
	}
}

// Nothing says from which field the result is.
bad_other_field :: proc(left, right: string, a: Allocator) {
	matcher := Matcher{haystack = left, pattern = right}
	found := next_match(&matcher)
	delete(right, a)
	look(found) // ERROR: `look` needs live memory in `s`
}

bad_separate :: proc(left, right: string, a: Allocator) {
	left_rest, right_rest := left, right
	c := split(&left_rest, &right_rest)
	delete(left, a)
	next_char(&right_rest)
	look(c) // ERROR: `look` needs live memory in `s`
}

bad_loop :: proc(rest: ^string) -> string {
	for len(rest) > 0 {
		next_char(rest) // ERROR: `next_char` needs live memory in `rest^`
	}
	return ""
}

bad_loop_source :: proc(left, right: ^string) {
	s := left^
	for len(s) > 0 { // ERROR: invariant `s via old(left^) and owns right` must hold after each iteration
		s = right^
	}
}

bad_freed_in_loop :: proc(s: string, a: Allocator) {
	rest := s
	for len(rest) > 0 {
		next_char(&rest)
		delete(s, a) // ERROR: needs `owns s from a`, which isn't proved
	}
}

// The value points back to memory which the callee owns.
bad_cycle :: proc(a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.next = n
	own_node(n) // ERROR: `own_node` needs live memory in `n.next`
}

own_node :: proc(n: ^Node) {
}

unowned :: proc(rest: ^string) {
}

not_owned_at_the_end :: proc(rest: ^string) {
}
