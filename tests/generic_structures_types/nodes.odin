package generic_structures_types

Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

look :: proc(n: ^Node(int)) {
}
