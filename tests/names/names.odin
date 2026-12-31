package names

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	name: string,
}

View :: struct {
	node:  ^Node,
	count: int,
}

last :: proc(n: ^Node) -> ^Node {
	n := n
	for n != nil && n.next != nil {
		n = n.next
	}
	return n
}

// `first` in the invariant is the local variable, which the loop doesn't change.
last_of_local :: proc(first: ^Node) -> ^Node {
	res := first
	{
		first := first
		for res != nil && res.next != nil {
			res = res.next
		}
	}
	return res
}

last_of_view :: proc(view: View) -> ^Node {
	view := view
	for view.node != nil && view.node.next != nil {
		view.node = view.node.next
		view.count += 1
	}
	return view.node
}

unnamed :: proc(s: string, a: Allocator) -> (^Node, string, bool) {
	n := new(Node, a)
	return n, s[len(s) / 2:], n != nil
}

use_unnamed :: proc(s: string, a: Allocator) -> string {
	n, half, ok := unnamed(s, a)
	if ok {
		free(n, a)
	}
	return half
}

// A local variable can hide a result too.
named :: proc(n, other: ^Node) -> (res: ^Node, count: int) {
	res = n
	{
		res := other
		for res != nil {
			res = res.next
			count += 1
		}
	}
	return
}

use_named :: proc(n: ^Node, a: Allocator) -> ^Node {
	other := new(Node, a)
	res, _ := named(n, other)
	free(other, a)
	return res
}

skip_spaces :: proc(rest: ^string) -> string {
	if len(rest) > 0 {
		rest^ = rest[1:]
	}
	for len(rest) > 0 && rest[0] == ' ' {
		rest^ = rest[1:]
	}
	return rest^
}

// The parameter is hidden, but its memory is the same.
hidden_pointer :: proc(rest, other: ^string) -> string {
	rest := rest
	old := rest^
	for len(old) > 0 {
		old = old[1:]
		rest^ = old
		rest = rest
	}
	return old
}

// They are keywords only before a parenthesis.
keywords :: proc(old, param: ^Node) -> ^Node {
	old := old
	for old != nil && old.next != nil {
		old = old.next
	}
	return old
}

destroy :: proc(n: ^Node, a: Allocator) {
	n := n
	for n != nil {
		next := n.next
		free(n, a)
		n = next
	}
}

consume :: proc(first: ^Node, a: Allocator) {
	destroy(first, a)
}

wrapper :: proc(n: ^Node, a: Allocator) -> int {
	count := 0
	for i in 0 ..< 3 {
		n := View{count = i}
		count += n.count
	}
	destroy(n, a)
	return count
}

next_word :: proc(rest: ^string) -> string {
	s := rest^
	i := strings.index_byte(s, ' ') // UNPROVED: the contract of `strings.index_byte` is trusted
	if i < 0 {
		rest^ = ""
		return s
	}
	rest^ = s[i + 1:]
	return s[:i]
}

skip_prefix :: proc(rest: ^string, prefix: string) {
	if len(rest) >= len(prefix) && rest[:len(prefix)] == prefix {
		rest^ = rest[len(prefix):]
	}
}

skip_any :: proc(rest: ^string, prefixes: []string) {
	for prefix in prefixes {
		skip_prefix(rest, prefix)
	}
}

second_word :: proc(s: string, a: Allocator) -> string {
	rest := s
	prefix := strings.clone("a ", a) // UNPROVED: the contract of `strings.clone` is trusted
	skip_prefix(&rest, prefix)
	delete(prefix, a)
	skip_any(&rest, {"the ", "an "})
	next_word(&rest)
	return next_word(&rest)
}

advance :: proc(rest: ^^Node, other: ^Node) {
	if rest^ != nil {
		rest^ = rest^.next
	}
}

// `rest` can't be from `other`, and the same is known about pointers which are read through it.
read_before_free :: proc(n: ^Node, a: Allocator) -> string {
	rest := n
	other := new(Node, a)
	advance(&rest, other)
	next := rest.next if rest != nil else nil
	free(other, a)
	return next.name if next != nil else ""
}
