package temp_guards

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

double :: proc(s: string, a: Allocator) -> string {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD(ignore = a == context.temp_allocator)
	twice := strings.concatenate({s, s}, context.temp_allocator) // UNPROVED: the contract of `strings.concatenate` is trusted
	return strings.clone(twice, a) // UNPROVED: the contract of `strings.clone` is trusted
}

sum_lengths :: proc(names: []string) -> (total: int) {
	for name in names {
		runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
		line := strings.concatenate({name, "\n"}, context.temp_allocator)
		defer total += len(strings.clone(line, context.temp_allocator))
		if line == "\n" {
			break
		}
	}
	return
}

in_case :: proc(x: int, a: Allocator) {
	context.temp_allocator = a
	switch x {
	case 1:
		runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
		context.temp_allocator = context.allocator
	}
}

ignored :: proc() -> ^int {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD(true)
	return new(int, context.temp_allocator)
}

compared :: proc(p: ^int, a, b: Allocator) {
	if a == b {
		free(p, b)
	} else if b != a {
		free(p, a)
	} else {
		free(p, a)
		free(p, a)
	}
}
