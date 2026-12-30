package conditional

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	value: int,
}

Two :: struct {
	x, y: ^Node,
}

// Only the selected operand is evaluated.
selected :: proc(x, y: ^Node, is_first: bool, a: Allocator) {
	n := x if is_first else y
	free(n, a)
	free(is_first ? y : x, a)
}

evaluated :: proc(p: ^Node, is_freed: bool, a: Allocator) {
	value := free_node(p, a) if is_freed else 2
	if !is_freed {
		p.value = value
		free(p, a)
	}
}

free_node :: proc(p: ^Node, a: Allocator) -> int {
	free(p, a)
	return 1
}

length :: proc(n: ^Node) -> int {
	return 0 if n == nil else 1 + length(n.next)
}

// Operands without a type get it from the other one or from the place where the value is used.
without_type :: proc(n: ^Node, xs: []int, is_set: bool) {
	p := n if is_set else nil
	if p != nil {
		p.value = 1
	}
	q := nil if is_set else n
	if is_set && q != nil {
		q.next.next.next.next = nil // never happens
	}
	r: ^Node = nil if is_set else nil
	name := "static" if is_set else n.name if n != nil else ""
	two: Two = {} if is_set else {y = n}
	if two.y != nil {
		two.y.value = len(name) + min(1 if is_set else 2, 3)
	}
	_, _ = r, p
}

iterated :: proc(xs, ys: []int, first, second: [2]^Node, is_first: bool) {
	xs := xs
	for x in xs if is_first else ys {
		xs = ys[:x if x < len(ys) else 0]
	}
	nodes := first if is_first else second
	for n in nodes {
		if n != nil {
			n.value = 1
		}
	}
	xs[0] = (xs if is_first else ys)[1:][0]
}

arena :: proc(name: string, count: int, a: Allocator) -> ^Node {
	n, _ := new(Node, a)
	if n == nil {
		return nil
	}
	n.name = strings.clone(name, a) if count > 1 else "none" // UNPROVED: the contract of `strings.clone` is trusted
	n.next = arena(name, count - 1, a) if count > 0 else nil
	return n if count != 5 else n.next
}
