package default_values_errors

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
	name: string,
}

shared: ^Node
texts := "text"
counter := 1

// It isn't zero.
bad_result :: proc(a: Allocator) -> (is_freed := true) {
	n := new(Node, a)
	if n == nil {
		return
	}
	free(n, a)
	if is_freed {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
	return
}

bad_result_counter :: proc(a: Allocator) -> (count := counter) {
	n := new(Node, a)
	if n == nil {
		return
	}
	free(n, a)
	if count != 0 {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
	return
}

bad_result_literal :: proc(a: Allocator) -> (count := 5) {
	n := new(Node, a)
	if n == nil {
		return
	}
	free(n, a)
	if count == 5 {
		n.next = nil // ERROR: `n.next` isn't proved to be in live memory
	}
	return
}

bad_result_global :: proc() -> (n := shared) { // ERROR: this default value of a result isn't supported yet: `shared`
	return
}

free_unless :: proc(n: ^Node, a: Allocator, keep: bool = true) {
	if !keep {
		free(n, a)
	}
}

// The body can't rely on default values.
bad_parameter :: proc(n: ^Node, a: Allocator, keep: bool = true) {
	if !keep {
		free(n, a) // ERROR: `free(n, a)` needs `owns n from a`, which isn't proved
	}
}

global_pointer :: proc(n := shared) {
}

global_text :: proc(s := texts) {
}

literal :: proc(n := &Node{}) {
}

constant :: proc(n := Node{name = "x"}) {
}

take :: proc(n: ^Node = nil, a: Allocator) {
	free(n, a)
}

need :: proc(n: ^Node = nil) {
}

bad_calls :: proc(a: Allocator) {
	global_pointer() // ERROR: argument `n` must be passed explicitly: `global_pointer()`
	global_text() // ERROR: argument `s` must be passed explicitly
	literal() // ERROR: argument `n` must be passed explicitly
	constant() // ERROR: argument `n` must be passed explicitly
}

bad_requirement :: proc(a: Allocator) {
	need() // ERROR: `need` requires `n != nil`, but `n != nil` isn't proved
	take(a = a)
}
