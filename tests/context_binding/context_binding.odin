package context_binding

Node :: struct {
	next: ^Node,
}

without_context :: proc "contextless" (n: ^Node) {
}

other_field :: proc(n: ^Node) {
}

whole :: proc(n: ^Node) {
}

not_owned :: proc() {
}
