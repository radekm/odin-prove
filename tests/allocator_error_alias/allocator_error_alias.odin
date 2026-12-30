// It must not name `runtime.Allocator_Error`, only its alias.
package allocator_error_alias

import "core:mem"

create :: proc(a: mem.Allocator) -> (^int, mem.Allocator_Error) {
	n, err := new(int, a)
	if err != nil {
		return nil, err
	}
	n^ = 1
	return n, nil
}
