package entry_points

import "core:testing"

Node :: struct {
	next: ^Node,
}

frame :: proc() {
	_ = new(Node, context.temp_allocator)
	free_all(context.temp_allocator)
}

work :: proc(scratch := context.temp_allocator) {
	free_all(scratch)
}

nothing :: proc() {
}

main :: proc() {
	kept := new(Node)
	for i in 0 ..< 3 {
		n := new(Node, context.temp_allocator)
		if n != nil {
			n.next = nil
		}
		frame()
		free_all(context.temp_allocator)
	}
	for _ in 0 ..< 3 {
		nothing()
	}
	work()
	if kept != nil {
		kept.next = nil
	}
	free(kept)
}

@(test)
test_without_proof :: proc(t: ^testing.T) {
	n := new(Node)
	frame()
	free_all(context.temp_allocator)
	free(n)
}

run_again :: proc() {
	main()
}
