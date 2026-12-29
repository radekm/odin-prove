package switches

import "base:runtime"

Allocator :: runtime.Allocator

Kind :: enum {
	Empty,
	Small,
	Large = 5,
	Huge,
}

Node :: struct {
	next: ^Node,
	kind: Kind,
}

always_freed :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0:
		free(p, a)
	case 1, 2 ..= 5, 7 ..< 9:
		free(p, a)
	case:
		free(p, a)
	}
}

not_freed_by_default :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0:
		free(p, a)
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

ranges :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0 ..= 3:
		if x == 4 || x < 0 {
			impossible(p, a)
		}
	case 4 ..< 6:
		if x == 6 || x == 3 {
			impossible(p, a)
		}
	case:
		if x == 0 || x == 3 || x == 4 || x == 5 {
			impossible(p, a)
		}
	}
}

impossible :: proc(p: ^Node, a: Allocator) {
}

correlated :: proc(p: ^Node, kind: Kind, a: Allocator) {
	kind := kind
	switch kind {
	case .Empty, .Small:
		free(p, a)
	case Kind.Large:
		kind = .Huge
	case .Huge:
	}
	if kind == .Huge || kind != .Empty && kind != .Small {
		free(p, a)
	}
}

// Conversions can create other values than the named ones.
all_named :: proc(p: ^Node, kind: Kind, a: Allocator) {
	switch kind {
	case .Empty, .Small, .Large, .Huge:
		free(p, a)
	}
	if kind != .Empty && kind != .Small && kind != .Large && kind != .Huge {
		free(p, a)
	}
}

fallthroughs :: proc(p, q: ^Node, x: int, a: Allocator) {
	switch x {
	case 0:
		free(q, a)
		fallthrough
	case 1:
		free(p, a)
		return
	case:
		free(p, a)
		fallthrough
	case 2:
		if x != 2 {
			return
		}
	}
	free(p, a)
}

freed_after_fallthrough :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0:
		free(p, a)
		fallthrough
	case 1:
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	}
}

without_tag :: proc(p, q: ^Node, a: Allocator) {
	switch {
	case p == nil:
	case p.next == nil, p.next == p:
		free(p, a)
	case true:
		free(p, a)
	case:
		free(p, a)
		free(p, a) // this case can't happen
	}
}

pointers :: proc(p: ^Node, a: Allocator) {
	switch next := p; next {
	case nil:
	case p:
		free(next, a)
	case:
		free(nil, a)
		free(p, a)
		free(p, a) // this case can't happen
	}
}

// Following values are evaluated only when the previous ones don't match.
take :: proc(p: ^Node, a: Allocator) -> int {
	free(p, a)
	return 1
}
evaluation_order :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case 0, take(p, a):
	}
	if x == 0 {
		free(p, a)
	}
}
evaluated_twice :: proc(p: ^Node, x: int, a: Allocator) {
	switch x {
	case take(p, a):
	case 5, take(p, a): // ERROR: `take` requires `owns p from a`, but `owns p from a` isn't proved
	}
}

strings_and_floats :: proc(p: ^Node, s: string, f: f64, a: Allocator) {
	switch s {
	case "":
		free(p, a)
		return
	case "a", "b":
		if s == "" {
			free(p, a)
			free(p, a)
		}
	}
	switch f {
	case 0.5:
		free(p, a)
	case 0 ..< 1:
		if f == 0.5 {
			free(p, a)
		}
	}
	free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
}

breaks :: proc(first: ^Node, a: Allocator) {
	n := first
	loop: for n != nil {
		next := n.next
		outer: switch n.kind {
		case .Empty:
			break
		case .Small:
			switch {
			case next == nil:
				break outer
			}
			break outer
		case .Large:
			free(n, a)
			n = next
			continue
		case .Huge:
			break loop
		}
		free(n, a)
		n = next
	}
	destroy(n, a)
}

break_leaves_only_switch :: proc(p: ^Node, a: Allocator) {
	for {
		switch p.kind {
		case .Empty, .Small, .Large:
			free(p, a)
			break
		case .Huge:
		}
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
		break
	}
}

destroy :: proc(first: ^Node, a: Allocator) {
	switch {
	case first != nil:
		destroy(first.next, a)
		free(first, a)
	}
}

constants :: proc(p: ^Node, a: Allocator) {
	done := false
	if done == true {
		free(p, a)
	}
	switch done {
	case false:
		free(p, a)
	}
}
