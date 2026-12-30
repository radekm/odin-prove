package literal_addresses

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
	next:  ^Node,
}

Buffer :: struct {
	text:  string,
	bytes: []u8,
	used:  int,
}

sum :: proc(n: ^Node) -> int {
	return n.value + (sum(n.next) if n.next != nil else 0)
}

change :: proc(n: ^Node, next: ^Node) {
	n.next = next
}

nested :: proc() -> int {
	return sum(&Node{1, &Node{2, &{value = 3}}})
}

local :: proc(p: ^int, a: Allocator) {
	n := &Node{value = 1}
	n.value = 2
	n^ = {value = 3}
	change(n, nil)
	n = &Node{}
	if n.value != 0 || n.next != nil {
		free(p, a)
	}
	free(p, a)
	xs := &[2]int{1, 2}
	xs[1] = 3
}

assigned :: proc(is_first: bool) -> int {
	n: ^Node
	if is_first {
		n = &{value = 1}
		change(n, nil)
		return n.value
	}
	n = &{value = 2}
	return n.value
}

in_header :: proc() -> int {
	if n := (&Node{value = 1}); n.value == 1 {
		return n.value
	}
	switch n := (&Node{}); sum(n) {
	case 1:
		return n.value
	}
	return 0
}

fill :: proc(buffer: ^Buffer, a: Allocator) {
	if buffer.bytes == nil {
		buffer.bytes = make([]u8, len(buffer.text), a)
		copy(buffer.bytes, buffer.text)
	}
	buffer.used += 1
}

in_loop :: proc(text: string, a: Allocator) {
	buffer := &Buffer{text = text}
	defer delete(buffer.bytes, a)
	for buffer.used < 10 {
		n := &Node{value = buffer.used}
		fill(buffer, a)
		if sum(n) != 0 {
			break
		}
	}
	fill(buffer, a)
}

contents_first :: proc(n: ^Node, a: Allocator) {
	copied := &Node{next = n}
	next := copied.next
	copied = &Node{value = copied.value, next = copied}
	free(next, a)
	copied.next.value = 1
}
