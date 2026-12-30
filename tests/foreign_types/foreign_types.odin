// `shapes.Node` and `shapes.Leaf` aren't exported, because the program doesn't name them.
package foreign_types

import "base:runtime"
import "core:c"
import "shapes"

Allocator :: runtime.Allocator

Node :: struct {
	value: int,
}

Leaf :: struct {
	size: int,
}

own_node :: proc(n: ^Node) -> int {
	return n.value // ERROR: field of type `^Node` isn't supported yet
}

returned_node :: proc() {
	n := shapes.first() // ERROR: `shapes.first` has no contract
}

own_leaf :: proc(l: ^Leaf) -> int {
	return l.size // ERROR: field of type `^Leaf` isn't supported yet
}

leaf :: proc(t: ^shapes.Tree) -> bool {
	return t.root == nil
}

point :: proc(p: ^shapes.Point, named: ^shapes.Named) -> int {
	return p.x + named.point.x
}

Hidden :: struct {
	value: ^int,
}

Clash :: struct {
	value: ^int,
}

fields :: proc(b: ^shapes.Box) -> int {
	b.outer.holder.number = 1
	b.outer.holder.color = .Green
	if next := b.outer.holder.item.next; next != nil {
		return len(next.name) + int(b.outer.holder.number)
	}
	item := b.outer.holder.items[4]
	return len(item.name)
}

zero :: proc(a: Allocator) {
	b := new(shapes.Box, a)
	if b == nil {
		return
	}
	if b.outer.other != nil || b.outer.holder.item.next != nil {
		free(b, a) // never happens
	}
	free(b, a)
}

freed :: proc(b: shapes.Box, other: ^shapes.Box, a: Allocator) {
	b := b
	b.outer = other.outer
	free(other, a)
	next := b.outer.holder.item.next
	if next != nil {
		_ = next.name // ERROR: `next.name` isn't proved to be in live memory
	}
}

// `n` has type `Hidden` of the other package.
hidden :: proc(b: ^shapes.Box) {
	n := b.outer.holder.link^ // ERROR: type `shapes.Hidden` can't be told apart from another one with the same name
	_ = n
	for link in b.outer.holder.links { // ERROR: type `shapes.Hidden` can't be told apart from another one with the same name
		_ = link
	}
}

own_hidden :: proc(h: ^Hidden) -> int {
	return h.value^
}

// The compiler chooses one of two declarations.
target :: proc(b: ^shapes.Box) -> u64 {
	return b.outer.holder.word.value // ERROR: field of type `Word` isn't supported yet
}

clash :: proc(w: ^shapes.Wrapper, own: ^Clash) -> int {
	return w.unused.value^ + own.value^
}

c_int :: proc(x: c.int, y: int) -> int {
	return int(x) + y
}

raw :: proc(b: ^shapes.Box) -> int {
	return b.outer.holder.raw.pointer^ // ERROR: field of type `Raw` isn't supported yet
}

Pointed :: struct {
	value: int,
}

through_alias :: proc(h: ^shapes.Pointer_Holder) -> ^int {
	return h.pointer.value // ERROR: field of type `^Pointed` isn't supported yet
}
