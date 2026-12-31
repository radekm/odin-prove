package string_builder_errors

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

text_after_write :: proc(a: Allocator) -> int {
	b := strings.builder_make(a) // UNPROVED: the contract of `strings.builder_make_none` is trusted
	strings.write_string(&b, "x") // UNPROVED: the contract of `strings.write_string` is trusted
	s := strings.to_string(b) // UNPROVED: the contract of `strings.to_string` is trusted
	strings.write_string(&b, "y")
	return int(s[0]) // ERROR: `s[0]` isn't proved to be in live memory
}

copy_after_write :: proc(a: Allocator) {
	b := strings.builder_make(a)
	c := b
	strings.write_string(&b, "x")
	strings.write_string(&c, "y") // ERROR: but `owns c.buf` isn't proved
}

text_after_destroy :: proc(a: Allocator) -> string {
	b := strings.builder_make(a)
	defer strings.builder_destroy(&b) // UNPROVED: the contract of `strings.builder_destroy` is trusted
	strings.write_string(&b, "x")
	return strings.to_string(b) // ERROR: `text_after_destroy` ensures `return in a`
}

destroy_twice :: proc(a: Allocator) {
	b := strings.builder_make(a)
	strings.write_string(&b, "x")
	c := b
	strings.builder_destroy(&b)
	strings.builder_destroy(&b)
	strings.builder_destroy(&c) // ERROR: but `owns c.buf` isn't proved
}

write_own_text :: proc(a: Allocator) {
	b := strings.builder_make(a)
	strings.write_string(&b, "x")
	strings.write_string(&b, strings.to_string(b)) // ERROR: `strings.write_string` needs live memory in `s`
}

write_after_reset :: proc() {
	b := strings.builder_make(context.temp_allocator)
	strings.write_string(&b, "x")
	free_all(context.temp_allocator)
	strings.write_string(&b, "x") // ERROR: but `owns b.buf` isn't proved
}

delete_text :: proc(a: Allocator) {
	b := strings.builder_make(a)
	strings.write_string(&b, "x")
	delete(strings.to_string(b), a) // ERROR: `delete(strings.to_string(b), a)` needs
}

// When it fails, the first write would use `context.allocator`.
make_unchecked :: proc(a: Allocator) -> strings.Builder {
	b := strings.builder_make(10, a) // UNPROVED: the contract of `strings.builder_make_len` is trusted
	return b // ERROR: `make_unchecked` ensures `owns return.buf from a`
}

init_unchecked :: proc(a: Allocator) -> strings.Builder {
	b: strings.Builder
	strings.builder_init(&b, 10, a) // UNPROVED: the contract of `strings.builder_init_len` is trusted
	return b // ERROR: `init_unchecked` ensures `owns return.buf from a`
}

write_unowned :: proc(b: ^strings.Builder) {
	strings.write_string(b, "x") // ERROR: but `owns b` isn't proved
}
