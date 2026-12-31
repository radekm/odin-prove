package enumerations

import "base:runtime"

Allocator :: runtime.Allocator
Allocator_Error :: runtime.Allocator_Error

Status :: enum {
	Done,
	Failed,
	Stopped,
}

Node :: struct {
	value: int,
}

Result :: struct {
	node:   ^Node,
	status: Status,
}

create :: proc(a: Allocator) -> (n: ^Node, err: Allocator_Error) {
	n = new(Node, a) or_return
	n.value = 1
	return
}

use :: proc(a: Allocator) -> Allocator_Error {
	n, err := create(a)
	if err != nil {
		return err
	}
	n.value += 1
	free(n, a)

	m := create(a) or_return
	free(m, a)

	if k, k_err := create(a); k_err == .None {
		free(k, a)
	}
	return nil
}

// When it fails, the caller still owns the node.
take :: proc(n: ^Node, is_wanted: bool, a: Allocator) -> Status {
	if !is_wanted {
		return .Failed
	}
	free(n, a)
	return .Done
}

give :: proc(a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	switch take(n, n.value == 0, a) {
	case .Done:
	case .Failed, .Stopped:
		free(n, a)
	}
}

make_result :: proc(a: Allocator) -> Result {
	n := new(Node, a)
	return {n, .Failed if n == nil else .Done}
}

use_result :: proc(a: Allocator) {
	r := make_result(a)
	if r.status == .Done {
		r.node.value = 1
	}
	destroy_result(r, a)
}

destroy_result :: proc(r: Result, a: Allocator) {
	if r.status == .Done {
		free(r.node, a)
	}
}

free_once :: proc(n: ^Node, a: Allocator) {
	status := Status.Failed
	for i in 0 ..< 3 {
		if status != .Done && i == 1 {
			free(n, a)
			status = .Done
		}
	}
	if status != nil {
		free(n, a)
	}
}
