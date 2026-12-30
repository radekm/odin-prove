package copies

import "base:runtime"

Allocator :: runtime.Allocator

Buffer :: struct {
	text:  string,
	bytes: []u8,
}

Node :: struct {
	value: int,
	name:  string,
}

clone_bytes :: proc(s: string, a: Allocator) -> []u8 {
	bytes := make([]u8, len(s), a)
	copy(bytes, s)
	return bytes
}

to_string :: proc(bytes: []u8) -> string {
	return string(bytes)
}

owned_string :: proc(s: string, a: Allocator) {
	name := string(clone_bytes(s, a))
	if name == "x" {
		delete(name, a)
		return
	}
	also_name := cast(string)clone_bytes(name, a)
	delete(also_name, a)
}

free_string :: proc(bytes: []u8, a: Allocator) {
	s := string(bytes)
	if s == "x" {
		delete(transmute(string)bytes, a)
	} else {
		delete(s, a)
	}
}

part :: proc(s: string, a: Allocator) -> string {
	bytes := make([]byte, len(s) + 1, a)
	count := copy(bytes, s)
	return string(bytes[:count])
}


lengths :: proc(p: ^int, a: Allocator) {
	xs, ys: [3]int
	if copy(xs[:], ys[:2]) == 3 {
		free(p, a)
	}
	if copy(xs[:0], ys[:]) != 0 {
		free(p, a)
	}
	free(p, a)
}

nothing_is_read :: proc(a: Allocator) {
	xs := make([]int, 3, a)
	ys: [3]int
	part := xs[:0]
	delete(xs, a)
	copy(ys[:], part)
	copy(part, ys[:])
	copy(xs[1:1], xs[:0])
}

numbers_to_live :: proc(to, from: []int) {
	copy(to, from)
	copy(to[1:], to)
}

pointers_in_arena :: proc(to, from: []Node, a: Allocator) {
	copy(to, from)
}

names :: proc(from: []string, a: Allocator) {
	to := make([]string, len(from), a)
	copy(to, from)
	is_x := len(to) > 0 && to[0] == "x"
	delete(to, a)
	_ = is_x
}

evaluated_before :: proc(buffer: ^Buffer, a: Allocator) -> u8 {
	i := lose(buffer, a)
	return string(buffer.bytes)[i]
}

lose :: proc(buffer: ^Buffer, a: Allocator) -> int {
	delete(buffer.bytes, a)
	buffer.bytes = make([]u8, 3, a)
	return 0
}
