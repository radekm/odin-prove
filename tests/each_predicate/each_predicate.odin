package each_predicate

import "base:runtime"

Allocator :: runtime.Allocator

Table :: struct {
	names: [2]string,
}

f :: proc(a: Allocator) {
}
