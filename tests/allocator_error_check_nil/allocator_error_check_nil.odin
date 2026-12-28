// It must not name the type of errors, because then it would be exported.
package allocator_error_check_nil

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}
Empty :: struct {}
Without_Size :: struct {
	inner: Empty,
}

check_error :: proc(a: Allocator) -> ^Node {
	n, err := new(Node, a)
	if err != nil {
		return nil
	}
	n.next = nil
	return n
}

check_success :: proc(a: Allocator) {
	n, err := new(Node, a)
	if err == nil {
		n.next = n
		free(n, a)
	}
}

check_second :: proc(a: Allocator) {
	n, m: ^Node
	n, _ = new(Node, a)
	other, err := new(Node, a)
	m = other
	if n == nil || err != nil {
		return
	}
	n.next, m.next = m, n
}

number :: proc(a: Allocator) {
	x, err := new(int, a)
	if err == nil {
		x^ = 1
	}
}

bad_swapped :: proc(a: Allocator) {
	n, err := new(Node, a)
	if err != nil {
		n.next = nil // ERROR: `n.next` may access memory through `nil`
	}
}

bad_unchecked :: proc(a: Allocator) {
	n, err := new(Node, a)
	n.next = nil // ERROR: `n.next` may access memory through `nil`
	_ = err
}

bad_wrong_error :: proc(a: Allocator) {
	n, _ := new(Node, a)
	_, err := new(Node, a)
	if err == nil {
		n.next = nil // ERROR: `n.next` may access memory through `nil`
	}
}

bad_without_size :: proc(a: Allocator) {
	n, err := new(Without_Size, a)
	if err == nil {
		inner := n.inner // ERROR: `n.inner` may access memory through `nil`
		_ = inner
	}
}
