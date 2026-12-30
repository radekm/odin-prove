package shapes

import "base:runtime"
import "core:c"
import "inner"

Node :: struct {
	value: int,
	next:  ^Node,
}

Leaf :: struct {
	next: ^Leaf,
}

Tree :: struct {
	root: ^Leaf,
}

Point :: struct {
	x: int,
}

Named :: struct {
	point: ^Point,
	error: runtime.Allocator_Error,
}

SIZE :: 2
COUNT :: (SIZE << 1) + inner.EXTRA * 1

Color :: enum u8 {
	Red,
	Green = 4,
}

Alias :: inner.Item

Hidden :: struct {
	value: ^int,
}

Link :: distinct ^Hidden
Links :: distinct []Hidden

when size_of(int) == 8 {
	Word :: struct {
		value: u64,
	}
} else {
	Word :: struct {
		value: u32,
	}
}

Holder :: struct {
	item:   Alias,
	items:  [COUNT]^inner.Item,
	color:  Color,
	number: c.int,
	link:   Link,
	links:  Links,
	word:   Word,
	raw:    Raw,
}

Raw :: struct #raw_union {
	pointer: ^int,
	number:  int,
}

// Its type is written as `^Pointed`, which isn't mentioned in this file.
Pointer_Holder :: struct {
	pointer: inner.Pointer,
}

// The program never names it.
Outer :: struct {
	holder: Holder,
	other:  ^Outer,
}

Box :: struct {
	outer: Outer,
}

// Holds a type with the same name as one of the program, but nobody uses the field.
Unused :: struct {
	other: struct {
		clash: ^Clash,
	},
	value: ^int,
}

Clash :: struct {
	size: int,
}

Wrapper :: struct {
	unused: Unused,
}

first :: proc(node: ^Node = nil) -> ^Node {
	return node
}
