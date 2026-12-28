package contradictions

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	other: ^Node,
	value: int,
}

// Bodies are wrong, but nobody can call the procedures.

nil_and_not_nil :: proc(p: ^Node, a: Allocator) {
	free(p, a)
	free(p, a)
}

owned_twice :: proc(p: ^Node, a: Allocator) {
	free(p, a)
	free(p, a)
}

owned_in_predicate :: proc(p: ^Node, a: Allocator) {
	free(p, a)
	free(p, a)
}

same_lists :: proc(p, q: ^Node, a: Allocator) {
	free(p, a)
	free(p, a)
}

same_arenas :: proc(a, b: Allocator) {}

owned_empty_string :: proc(s: string, a: Allocator) {}

// These can be called.

both_empty :: proc(p, q: ^Node, a: Allocator) {
	free(p, a)
}

not_empty :: proc(p: ^Node, a: Allocator) {
	p.value = 1
	free(p, a)
	free(p, a) // ERROR: needs `owns p from a`
}

// The search for a possible case gives up, the body is verified anyway.
too_deep :: proc(p: ^Node, a: Allocator) {
	free(p, a)
	free(p, a) // ERROR: needs `owns p from a`
}

unreadable :: proc(p: ^Node, a: Allocator) {}

// The invariant must hold before the loop, so it can't be contradictory.
invariant :: proc(p: ^Node, a: Allocator) {
	for { // ERROR: must hold before the loop, but `p != nil` isn't proved
		free(p, a)
	}
}

trusted_nil_and_not_nil :: proc() -> ^Node {return nil}

trusted_predicate :: proc(a: Allocator) -> (n: ^Node) {return nil}

trusted_changes_parameter :: proc(p: ^Node) {}

trusted_never_called :: proc(p: ^Node, a: Allocator) {}

trusted_too_deep :: proc(a: Allocator) -> ^Node {return nil}

trusted_unsupported :: proc(m: map[int]int, a: Allocator) {}

trusted_returns_block :: proc(p: ^Node, a: Allocator) -> ^Node {return p}

assert_not_nil :: proc(p: ^Node) {
	if p == nil {
		runtime.trap()
	}
}

take :: proc(p: ^Node, a: Allocator) {}

nothing :: proc() {}

calls_impossible :: proc(p: ^Node, a: Allocator) {
	_ = trusted_nil_and_not_nil() // ERROR: can never return, because `ensures` of `trusted_nil_and_not_nil`
	free(p, a)
}

// The callee can crash, so it's a good contract.
calls_assert :: proc(p: ^Node) {
	assert_not_nil(p)
	p.value = 1
}

calls_assert_on_both_paths :: proc(p, q: ^Node, choose: bool) {
	r: ^Node
	if choose {
		r = p
	}
	assert_not_nil(r)
	r.value = 1
}

calls_assert_with_nil :: proc(p: ^Node, a: Allocator) {
	if p == nil {
		assert_not_nil(p) // ERROR: `assert_not_nil(p)` can never return
		free(p, a)
	}
}

// The contradiction isn't visible until the caller's predicate is unfolded.
takes_owned :: proc(p: ^Node, a: Allocator) {
	if p == nil {
		return
	}
	take(p, a) // ERROR: `take(p, a)` can never return
	free(p, a)
	free(p, a)
}

// The branch is dead because of `requires`, the callee has nothing to do with it.
dead_branch :: proc(p, q: ^Node, a: Allocator) {
	if p == q {
		nothing()
	}
}

// A verified procedure can promise anything when it never returns.
never_returns :: proc() -> ^Node {
	for {
	}
}

calls_never_returns :: proc() {
	n := never_returns()
	n.value = 1
}
