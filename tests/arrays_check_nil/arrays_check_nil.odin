package arrays_check_nil

Node :: struct {
	value:    int,
	children: [2]^Node,
}

pointers :: proc(xs: ^[4]int, n: ^Node, parts: [2]^Node) {
	xs[0] = 1 // ERROR: `xs[0]` may access memory through `nil`
	if n != nil {
		for child in n.children {
			child.value = 1 // ERROR: `child.value` may access memory through `nil`
		}
		for &child in n.children {
			if m := child; m != nil {
				m.value = 1
			}
		}
	}
	if part := parts[0]; part != nil {
		part.value = 1
	}
}

part :: proc(xs: ^[4]int) -> []int {
	return xs[:] // ERROR: `xs` may access memory through `nil`
}

iterated :: proc(xs: ^[4]int) {
	for x in xs { // ERROR: `xs` may access memory through `nil`
	}
}
