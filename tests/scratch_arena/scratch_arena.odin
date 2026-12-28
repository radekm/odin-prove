package scratch_arena

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

process :: proc(names: []string, out, scratch: Allocator) -> (last: string) { // UNPROVED: `process` isn't verified, parameter `names`
	for name in names {
		tmp := strings.concatenate({name, "\n"}, scratch) // UNPROVED: the contract of `strings.concatenate` is trusted
		last = strings.clone(tmp, out) // UNPROVED: the contract of `strings.clone` is trusted
		free_all(scratch)
	}
	return
}
