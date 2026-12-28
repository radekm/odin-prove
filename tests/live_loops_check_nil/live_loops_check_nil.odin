package live_loops_check_nil

Node :: struct {
	next:  ^Node,
	value: int,
}

count :: proc(n: ^Node) -> (total: int) {
	n := n
	for n != nil {
		total += n.value
		n = n.next
	}
	return
}

bad_last :: proc(first: ^Node) -> int {
	n := first
	for n.next != nil { // ERROR: `n.next` may access memory through `nil`
		n = n.next
	}
	return n.value
}
