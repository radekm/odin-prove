package attributes

import "core:log"

DEBUG :: #config(DEBUG, true)
IS_SMALL :: size_of(int) == 1

@(disabled=!DEBUG)
store :: proc(p: ^^int, q: ^int) {
	p^ = q
}

@(disabled=false)
store_any :: proc(p: ^^$T, q: ^T) {
	p^ = q
}

@(disabled=IS_SMALL || (ODIN_NO_BOUNDS_CHECK && DEBUG))
store_first :: proc(p: ^^int, q: ^int) {
	p^ = q
}

@(disabled=ODIN_DISABLE_ASSERT)
check :: proc(is_valid: bool) {
	ensure(is_valid)
}

use :: proc(q: ^int) -> int {
	p: ^int
	store(&p, q)
	return p^
}

use_any :: proc(q: ^int) -> int {
	p: ^int
	store_any(&p, q)
	return p^
}

use_first :: proc(q: ^int) -> int {
	p: ^int
	store_first(&p, q)
	return p^
}

use_check :: proc(p: ^int, is_freed: bool) -> int {
	if is_freed {
		free(p)
	}
	check(!is_freed)
	return p^
}

use_library :: proc(p: ^int, is_freed: bool) -> int {
	if is_freed {
		free(p)
	}
	log.assert(!is_freed) // UNPROVED: the contract of `log.assert` is trusted
	return p^
}
