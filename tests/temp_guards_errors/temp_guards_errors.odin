package temp_guards_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

no_arena :: proc() {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD() // ERROR: needs `arena(context.temp_allocator)`, which isn't proved
}

returned :: proc() -> string {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
	return strings.clone("a", context.temp_allocator) // ERROR: `returned` ensures `return in context.temp_allocator` // UNPROVED: `strings.clone`
}

after_block :: proc() -> bool {
	s: string
	{
		runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
		s = strings.clone("a", context.temp_allocator)
	}
	return s == "b" // ERROR: `s` isn't proved to be in live memory
}

deferred_before :: proc() {
	s: string
	defer _ = s == "b" // ERROR: `s` isn't proved to be in live memory
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
	s = strings.clone("a", context.temp_allocator)
}

maybe_ignored :: proc(ignore: bool) -> string {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD(ignore)
	return strings.clone("a", context.temp_allocator) // ERROR: `maybe_ignored` ensures `return in context.temp_allocator`
}

original_allocator :: proc(a: Allocator) -> string {
	context.temp_allocator = a
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
	s := strings.clone("a", context.temp_allocator)
	context.temp_allocator = context.allocator
	return s // ERROR: `original_allocator` ensures `return in a`
}

arena_lost :: proc() {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
	take_arena()
} // ERROR: end of the block with `runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()` needs `arena(context.temp_allocator)`

take_arena :: proc() {
}

elsewhere :: proc() {
	defer {
		runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD() // ERROR: it can be called only by a separate statement in a block
	}
	_, _ = runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD() // ERROR: it can be called only by a separate statement in a block
}

other_allocator :: proc(p: ^int, a, b: Allocator) {
	if a == b {
		free(p, b)
	} else {
		free(p, b) // ERROR: `free(p, b)` needs `owns p from b`, but only `owns p from a` is proved
	}
}
