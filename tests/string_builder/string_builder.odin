package string_builder

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Report :: struct {
	text:  strings.Builder,
	lines: int,
}

numbers :: proc(xs: []int, a: Allocator) -> string {
	b := strings.builder_make(context.temp_allocator) // UNPROVED: the contract of `strings.builder_make_none` is trusted
	for x, i in xs {
		if i > 0 {
			strings.write_string(&b, ", ") // UNPROVED: the contract of `strings.write_string` is trusted
		}
		strings.write_int(&b, x) // UNPROVED: the contract of `strings.write_int` is trusted
	}
	res := strings.to_string(b) // UNPROVED: the contract of `strings.to_string` is trusted
	return strings.clone(res, a) // UNPROVED: the contract of `strings.clone` is trusted
}

all_writes :: proc() -> (total: int) {
	b := strings.builder_make(0, 16) // UNPROVED: the contract of `strings.builder_make_len_cap` is trusted
	defer strings.builder_destroy(&b) // UNPROVED: the contract of `strings.builder_destroy` is trusted
	total += strings.write_byte(&b, 'x') // UNPROVED: the contract of `strings.write_byte` is trusted
	total += strings.write_bytes(&b, {1, 2}) // UNPROVED: the contract of `strings.write_bytes` is trusted
	total += strings.write_rune(&b, 'x') // UNPROVED: the contract of `strings.write_rune` is trusted
	total += strings.write_quoted_rune(&b, 'x') // UNPROVED: the contract of `strings.write_quoted_rune` is trusted
	total += strings.write_quoted_string(&b, "x") // UNPROVED: the contract of `strings.write_quoted_string` is trusted
	total += strings.write_encoded_rune(&b, 'x') // UNPROVED: the contract of `strings.write_encoded_rune` is trusted
	strings.write_escaped_rune(&b, 'x', '"') // UNPROVED: the contract of `strings.write_escaped_rune` is trusted
	strings.write_encoded_and_escaped_rune(&b, 'x', '"') // UNPROVED: the contract of `strings.write_encoded_and_escaped_rune` is trusted
	total += strings.write_float(&b, 1, 'f', 3, 64) // UNPROVED: the contract of `strings.write_float` is trusted
	total += strings.write_f16(&b, 1, 'f') // UNPROVED: the contract of `strings.write_f16` is trusted
	total += strings.write_f32(&b, 1, 'f') // UNPROVED: the contract of `strings.write_f32` is trusted
	total += strings.write_f64(&b, 1, 'f') // UNPROVED: the contract of `strings.write_f64` is trusted
	total += strings.write_u64(&b, 1) // UNPROVED: the contract of `strings.write_u64` is trusted
	total += strings.write_i64(&b, 1) // UNPROVED: the contract of `strings.write_i64` is trusted
	total += strings.write_uint(&b, 1, 16) // UNPROVED: the contract of `strings.write_uint` is trusted
	_ = strings.pop_byte(&b) // UNPROVED: the contract of `strings.pop_byte` is trusted
	_, _ = strings.pop_rune(&b) // UNPROVED: the contract of `strings.pop_rune` is trusted
	_, _ = strings.builder_replace(&b, "a", "b", 1) // UNPROVED: the contract of `strings.builder_replace` is trusted
	_, _ = strings.builder_replace_all(&b, "a", "b") // UNPROVED: the contract of `strings.builder_replace_all` is trusted
	_ = strings.builder_grow(&b, 100) // UNPROVED: the contract of `strings.builder_grow` is trusted
	total += strings.builder_len(b) // UNPROVED: the contract of `strings.builder_len` is trusted
	total += strings.builder_cap(b) // UNPROVED: the contract of `strings.builder_cap` is trusted
	total += strings.builder_space(b) // UNPROVED: the contract of `strings.builder_space` is trusted
	strings.builder_reset(&b) // UNPROVED: the contract of `strings.builder_reset` is trusted
	return
}

// The first write takes `context.allocator`.
zero_value :: proc() -> int {
	b: strings.Builder
	defer strings.builder_destroy(&b)
	strings.write_string(&b, "x")
	return len(strings.to_string(b)) + len(b.buf)
}

make_checked :: proc(a: Allocator) -> (b: strings.Builder, err: runtime.Allocator_Error) {
	b = strings.builder_make(10, a) or_return // UNPROVED: the contract of `strings.builder_make_len` is trusted
	b.buf[0] = 'x'
	return
}

use_checked :: proc(a: Allocator) {
	b, err := make_checked(a)
	if err == nil {
		strings.write_string(&b, "y")
		strings.builder_destroy(&b)
	}
}

// When the allocation fails, the builder has no allocator, but it can still be used.
make_unchecked :: proc(a: Allocator) {
	b := strings.builder_make(10, a)
	strings.write_string(&b, "y")
	strings.builder_destroy(&b)
}

initialize :: proc(a: Allocator) {
	b: strings.Builder
	strings.builder_init(&b, a) // UNPROVED: the contract of `strings.builder_init_none` is trusted
	strings.write_string(&b, "x")
	strings.builder_destroy(&b)
	c, err := strings.builder_init(&b, 3, a) // UNPROVED: the contract of `strings.builder_init_len` is trusted
	if err == nil {
		strings.write_string(c, "x")
	}
	strings.write_string(&b, "x")
	strings.builder_destroy(&b)
	strings.builder_init(&b, 0, 3, a) // UNPROVED: the contract of `strings.builder_init_len_cap` is trusted
	strings.builder_destroy(&b)
}

add_line :: proc(r: ^Report, line: string) {
	strings.write_string(&r.text, line)
	strings.write_byte(&r.text, '\n')
	r.lines += 1
}

use_report :: proc(names: []string) -> int {
	r: Report
	defer strings.builder_destroy(&r.text)
	for name in names {
		add_line(&r, name)
	}
	return len(strings.to_string(r.text))
}

// Contracts of `strings.write_*` don't say that the allocator stays the same, `append` keeps it.
text_in_arena :: proc(name: string, a: Allocator) -> string {
	b := strings.builder_make(a)
	append(&b.buf, name)
	append(&b.buf, '!')
	return string(b.buf[:])
}
