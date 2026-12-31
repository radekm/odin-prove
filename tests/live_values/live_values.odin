package live_values

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

Matcher :: struct {
	haystack: string,
	pattern:  string,
	iter:     string,
	captures: [2]string,
	count:    int,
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

count_chars :: proc(s: string) -> int {
	rest := s
	count := 0
	for len(rest) > 0 {
		c := next_char(&rest)
		if c != " " {
			count += 1
		}
	}
	return count
}

count_owned :: proc(s: string, a: Allocator) -> int {
	count := 0
	{
		rest := s
		for c := next_char(&rest); c != ""; c = next_char(&rest) {
			count += 1
		}
	}
	delete(s, a)
	return count
}

// The result can be used even after the variable ends.
first_char :: proc(s: string) -> string {
	rest := s
	return next_char(&rest)
}

second_char :: proc(rest: ^string) -> string {
	next_char(rest)
	return next_char(rest)
}

skip :: proc(rest: ^string, count: int) -> string {
	for _ in 0 ..< count {
		next_char(rest)
	}
	return next_char(rest)
}

// `old` is the value from the beginning of the call.
skip_other :: proc(rest, other: ^string) -> string {
	for len(rest) > 0 {
		next_char(rest)
		next_char(other)
	}
	return next_char(rest)
}

next_match :: proc(matcher: ^Matcher) -> (res: string, ok: bool) {
	if len(matcher.iter) == 0 {
		return
	}
	res = next_char(&matcher.iter)
	matcher.captures[1] = matcher.captures[0]
	matcher.captures[0] = res
	matcher.count += 1
	return res, true
}

use_matcher :: proc(haystack, pattern: string) -> int {
	matcher := Matcher {
		haystack = haystack,
		pattern  = pattern,
		iter     = haystack,
	}
	count := 0
	for {
		res := next_match(&matcher) or_break
		if res == pattern || res == matcher.captures[1] {
			count += 1
		}
	}
	return count
}

// Values are separate when each one has its own `live`.
split :: proc(left, right: ^string) -> (a, b: string) {
	return next_char(left), next_char(right)
}

use_split :: proc(left, right: string, a: Allocator) {
	left_rest, right_rest := left, right
	first, second := split(&left_rest, &right_rest)
	delete(left, a)
	if second != "" && right_rest != "" {
		next_char(&right_rest)
	}
	left_rest = ""
	next_char(&left_rest)
}

swap_fields :: proc(matcher: ^Matcher) -> string {
	matcher.haystack = next_char(&matcher.pattern)
	return matcher.haystack
}

use_fields :: proc(left, right: string, a: Allocator) {
	matcher := Matcher{haystack = left, pattern = right}
	found := swap_fields(&matcher)
	delete(left, a)
	if found != "" && matcher.pattern != "" {
		next_char(&matcher.haystack)
	}
}

length :: proc(p: ^string) -> int {
	if p == nil {
		return 0
	}
	return len(next_char(p))
}

use_length :: proc(s: string) -> int {
	rest := s
	return length(&rest) + length(nil)
}

advance :: proc(cursor: ^Cursor) -> ^Node {
	n := cursor.node
	if n != nil {
		n.value += 1
		cursor.node = n.next
	}
	return n
}

sum :: proc(first: ^Node, a: Allocator) -> int {
	cursor := Cursor{first}
	total := 0
	for {
		n := advance(&cursor)
		if n == nil {
			break
		}
		total += n.value
	}
	if first != nil {
		first.next = nil // nothing uses the cursor anymore
	}
	return total
}

// Memory of the cursor is in the arena, so pointers from the arena can be stored there.
extend :: proc(first: ^Node, a: Allocator) {
	cursor := Cursor{first}
	n := advance(&cursor)
	if n != nil {
		n.next = new(Node, a)
	}
}

read_only :: proc(rest: ^string) -> int {
	count := 0
	for i in 0 ..< len(rest) {
		count += int(rest[i])
	}
	return count
}

take :: proc(rest: ^string) {
	c := next_char(rest)
	rest^ = c
	rest^ = "static"
}

use_take :: proc(s: string, a: Allocator) {
	rest := s
	take(&rest)
	delete(s, a)
	rest = ""
}

first_of :: proc(p: ^[2]string) -> string {
	p[0] = p[1]
	return p[0]
}

use_first_of :: proc(s: string) -> string {
	names := [2]string{s, "x"}
	return first_of(&names)
}

trusted :: proc(rest: ^string) -> string {
	return rest^
}

use_trusted :: proc(s: string) -> string {
	rest := s
	return trusted(&rest)
}

next_other :: proc(rest: ^string, names: []string) -> string {
	return next_char(rest)
}

use_next_other :: proc(s: string) -> string {
	rest := s
	return next_other(&rest, {"a", s})
}

// `borrows live` only says that new values are from memory which the caller keeps live.
swap :: proc(left, right: ^string) {
	left^, right^ = right^, left^
}

use_swap :: proc(left: string) -> string {
	rest, name := left, left
	swap(&rest, &name)
	return name
}
