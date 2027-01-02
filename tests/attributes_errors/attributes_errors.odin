package attributes_errors

release :: proc(p: ^int) {
	free(p)
}

@(deferred_in=release)
guard :: proc(p: ^int) {
}

// `release` is called at the end of the block.
deferred :: proc(p: ^int) {
	guard(p) // ERROR: calling `guard` with attribute `deferred_in` isn't supported yet
}

false :: true
DEBUG :: #config(DEBUG, !true)
RELEASE :: !DEBUG

@(disabled=true)
store :: proc(p: ^^int, q: ^int) {
	p^ = q
}

// `p` stays `nil`.
call_removed :: proc(q: ^int) -> int {
	p: ^int
	store(&p, q) // ERROR: calling `store` isn't supported yet, `@(disabled=true)` removes the call
	return p^
}

deferred_call :: proc(p: ^^int, q: ^int) {
	defer store(p, q) // ERROR: calling `store` isn't supported yet
}

@(disabled=false)
shadowed :: proc() {
}

@(disabled=!DEBUG)
debug_only :: proc() {
}

@(disabled=(DEBUG || RELEASE) && !DEBUG)
combined :: proc() {
}

@(disabled=size_of(int) == 1)
unknown :: proc() {
}

@(disabled=!(size_of(int) == 1))
unknown_inside :: proc() {
}

constants :: proc() {
	shadowed() // ERROR: calling `shadowed` isn't supported yet, `@(disabled=false)` removes the call
	debug_only() // ERROR: calling `debug_only` isn't supported yet, `@(disabled=!DEBUG)` removes the call
	combined() // ERROR: calling `combined` isn't supported yet
	unknown() // ERROR: the value of `@(disabled=size_of(int) == 1)` of `unknown` isn't known
	unknown_inside() // ERROR: the value of `@(disabled=!(size_of(int) == 1))` of `unknown_inside` isn't known
}

// The body is verified, because it's called through variables.
@(disabled=true)
body :: proc(p: ^int) {
	free(p)
	p^ = 1 // ERROR: `p^` isn't proved to be in live memory
}

@(disabled=true)
generic :: proc(x: $T) {
}

set_text :: proc(x: string) {
}

set_any :: proc(x: $T) {
}

// Disabled procedures are never chosen.
set :: proc{store, set_text, set_any}

other_name :: store

names :: proc(p: ^^int, q: ^int) {
	@(disabled=true)
	nested :: proc() {
	}
	nested() // ERROR: calling `names.nested` isn't supported yet
	generic(1) // ERROR: calling `generic` isn't supported yet
	generic("a") // ERROR: calling `generic` isn't supported yet
	other_name(p, q) // ERROR: calling `store` isn't supported yet
	(store)(p, q) // ERROR: calling `store` isn't supported yet
	set(1)
}

@(disabled=true)
generic_type :: proc($T: typeid, p: ^T) {
	inner :: proc() {
	}
	inner()
	p^ = {}
}

generic_caller :: proc(p: ^$T) {
	generic_type(T, p) // ERROR: calling `generic_type` isn't supported yet
}

use_generic :: proc(p: ^int) {
	generic_caller(p)
}
