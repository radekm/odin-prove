// `shapes.Node` and `shapes.Leaf` aren't exported, because the program doesn't name them.
package foreign_types

import "shapes"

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
