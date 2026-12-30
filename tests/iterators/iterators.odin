package iterators

import "base:runtime"
import "core:strings"
import "core:text/match"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

Cursor :: struct {
	node:  ^Node,
	index: int,
}

Error :: enum {
	None,
	Bad_Number,
}

next_char :: proc(rest: ^string) -> (res: string, ok: bool) {
	s := rest^
	if len(s) == 0 {
		return
	}
	rest^ = s[1:]
	return s[:1], true
}

count_chars :: proc(s: string) -> int {
	rest := s
	count := 0
	for c in next_char(&rest) {
		if c == " " {
			continue
		}
		if c == "." {
			break
		}
		count += 1
	}
	return count
}

count_owned :: proc(s: string, a: Allocator) -> int {
	count := 0
	{
		rest := s
		for _ in next_char(&rest) {
			count += 1
		}
	}
	delete(s, a)
	return count
}

nested :: proc(left, right: string) -> int {
	count := 0
	left_rest := left
	outer: for a in next_char(&left_rest) {
		right_rest := right
		for b in next_char(&right_rest) {
			if a == b {
				continue outer
			}
			if b == "." {
				break outer
			}
		}
		count += 1
	}
	return count
}

find_char :: proc(s, wanted: string) -> string {
	rest := s
	for c in next_char(&rest) {
		if c == wanted {
			return c
		}
	}
	return ""
}

next_node :: proc(cursor: ^Cursor) -> (n: ^Node, index: int, is_last: bool, ok: bool) {
	n = cursor.node
	if n == nil {
		return
	}
	cursor.node = n.next
	cursor.index += 1
	return n, cursor.index, n.next == nil, true
}

sum_and_destroy :: proc(first: ^Node, a: Allocator) -> int {
	total := 0
	{
		cursor := Cursor{first, 0}
		for n, i, is_last in next_node(&cursor) {
			total += n.value * i
			n.value = 0
			if is_last {
				total += 1
			}
		}
	}
	destroy(first, a)
	return total
}

destroy :: proc(first: ^Node, a: Allocator) {
	if first != nil {
		destroy(first.next, a)
		free(first, a)
	}
}

pop :: proc(list: ^List, a: Allocator) -> (n: ^Node, ok: bool) {
	n = list.first
	if n == nil {
		return nil, false
	}
	list.first = n.next
	return n, true
}

destroy_list :: proc(list: ^List, a: Allocator) {
	for n in pop(list, a) {
		defer free(n, a)
		list.count -= 1
	}
}

// The arguments are evaluated before each iteration.
destroy_some :: proc(list: ^List, a: Allocator) {
	lists := list
	for n in pop(lists, a) {
		free(n, a)
		if list.count == 5 {
			return
		}
	}
}

// Loops which go through the first result, not through its elements.
next_chunk :: proc(rest: ^[]int) -> (chunk: []int, ok: bool) {
	if len(rest) < 2 {
		return
	}
	chunk = rest[:2]
	rest^ = rest[2:]
	return chunk, true
}

next_optional :: proc(rest: ^[]int) -> (chunk: []int, ok: bool) #optional_ok {
	return next_chunk(rest)
}

sum_chunks :: proc(xs: []int) -> int {
	total := 0
	rest := xs
	for chunk in next_chunk(&rest) {
		total += chunk[0]
	}
	rest = xs
	for chunk in (next_optional(&rest)) {
		for x in chunk {
			total += x
		}
	}
	return total
}

without_first :: proc(xs: []int) -> (rest: []int, err: runtime.Allocator_Error) #optional_allocator_error {
	return xs[1:], .None
}

// Only the first result is used, so this loop goes through its elements.
sum_rest :: proc(xs: []int) -> int {
	total := 0
	for x, i in without_first(xs) {
		total += x + i
	}
	return total
}

next_pair :: proc(rest: ^string) -> (res: [2]string, ok: bool) {
	res[0] = next_char(rest) or_return
	res[1] = next_char(rest) or_return
	return res, true
}

count_same :: proc(s: string) -> int {
	count := 0
	rest := s
	for pair in next_pair(&rest) {
		if pair[0] == pair[1] {
			count += 1
		}
	}
	return count
}

next_number :: proc(rest: ^string) -> (number: int, ok: bool, err: Error) {
	c, is_char := next_char(rest)
	if !is_char {
		return
	}
	if c[0] < '0' || c[0] > '9' {
		return 0, false, .Bad_Number
	}
	return int(c[0]), true, .None
}

// `or_return` in the header uses the last result, the previous one decides about the loop.
sum_numbers :: proc(s: string, n: ^Node) -> (total: int, err: Error) {
	rest := s
	for number in next_number(&rest) or_return {
		total += number + n.value
	}
	return total + n.value, .None
}

next_name :: proc(count: int, scratch: Allocator) -> (name: string, ok: bool) {
	free_all(scratch)
	if count == 0 {
		return
	}
	err: runtime.Allocator_Error
	name, err = strings.clone("name", scratch) // UNPROVED: the contract of `strings.clone` is trusted
	return name, err == .None
}

count_letters :: proc(scratch: Allocator) -> int {
	count := 3
	total := 0
	for name in next_name(count, scratch) {
		count -= 1
		if name != "" && name[0] != ' ' {
			total += len(name)
		}
	}
	return total
}

count_words :: proc(s: string) -> int {
	rest := s
	captures: [match.MAX_CAPTURES]match.Match
	count := 0
	for word in match.gfind(&rest, "%a+", &captures) { // UNPROVED: the contract of `text_match.gfind` is trusted
		if word != "a" {
			count += 1
		}
	}
	return count
}
