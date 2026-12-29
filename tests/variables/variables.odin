package variables

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	value: int,
}

List :: struct {
	first: ^Node,
	count: int,
}

push :: proc(list: ^List, value: int, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.value, n.next = value, list.first
	list.first = n
	list.count += 1
}

destroy :: proc(list: ^List, a: Allocator) {
	for n := list.first; n != nil; {
		next := n.next
		free(n, a)
		n = next
	}
	list^ = zero_list()
}

zero_list :: proc() -> List {
	list: List
	return list
}

list_on_stack :: proc(a: Allocator) -> int {
	list: List
	defer destroy(&list, a)
	push(&list, 1, a)
	push(&list, 2, a)
	list.count += 1
	return list.count
}

list_in_loop :: proc(count: int, a: Allocator) {
	list: List
	for i := 0; i < count; i += 1 {
		push(&list, i, a)
	}
	destroy(&list, a)
}

list_in_result :: proc(a: Allocator) -> (list: List) {
	push(&list, 1, a)
	push(&list, 2, a)
	return
}

list_on_heap :: proc(a, b: Allocator) {
	list := new(List, b)
	if list == nil {
		return
	}
	push(list, 1, a)
	destroy(list, a)
	free(list, b)
}

sum :: proc(list: ^List) -> int {
	total := 0
	for n := list.first; n != nil; n = n.next {
		total += n.value
	}
	return total
}

find :: proc(list: ^List, value: int) -> ^Node {
	for n := list.first; n != nil; n = n.next {
		if n.value == value {
			return n
		}
	}
	return nil
}

read_by_others :: proc(a: Allocator) -> int {
	list: List
	push(&list, 1, a)
	total := sum(&list)
	found := find(&list, 1)
	if found != nil {
		found.value = 2
		total += found.value + sum(&list)
	}
	destroy(&list, a)
	return total
}

borrowed_in_loop :: proc(a: Allocator) -> int {
	list: List
	push(&list, 1, a)
	found := find(&list, 1)
	total := 0
	for i := 0; i < 3; i += 1 {
		total += sum(&list)
		if found != nil {
			found.value = total
		}
		list.count = i
	}
	for n := list.first; n != nil; n = n.next {
		total += n.value + sum(&list)
	}
	destroy(&list, a)
	return total
}

numbers :: proc(p: ^Node, x: int, a: Allocator) {
	y := x
	q := &y
	if q^ == x {
		q^ = 5
		if y == 5 {
			free(p, a)
		}
	}
	(&y)^ = 6
	z := &q^
	if z^ != 6 || &y != q {
		free(p, a)
	}
}

set :: proc(p: ^int, value: int) {
	p^ = value
}

changed_by_call :: proc(x: int, a: Allocator) {
	p := new(Node, a)
	y := x
	set(&y, 1)
	if y == x {
		free(p, a)
	}
}

chain_on_stack :: proc() -> int {
	second := make_node(nil, 2)
	first := make_node(&second, 1)
	first.next.value = 3
	last := &first
	if last.next != nil {
		last = last.next
	}
	last.next = nil
	return first.value + second.value
}

make_node :: proc(next: ^Node, value: int) -> Node {
	node: Node
	node.next, node.value = next, value
	return node
}

pointer_to_pointer :: proc(p, q: ^Node, a: Allocator) {
	n := p
	where_ := &n
	free(where_^, a)
	where_^ = q
	free(n, a)
}

take :: proc(p: ^^Node, a: Allocator) {
	free(p^, a)
	p^ = nil
}

taken :: proc(p: ^Node, a: Allocator) {
	n := p
	take(&n, a)
	take(&n, a)
	if n != nil {
		free(n, a)
	}
}

each_iteration_has_its_own :: proc(a: Allocator) {
	for i := 0; i < 3; i += 1 {
		list: List
		push(&list, i, a)
		if i == 1 {
			continue
		}
		destroy(&list, a)
	}
}

variable_of_loop :: proc() {
	for i := 0; i < 3; i += 1 {
		set(&i, i + 1)
	}
	if x := 1; x == 1 {
		set(&x, 2)
	}
	switch x := 1; x {
	case 1:
		y := x
		set(&y, 2)
		set(&x, 2)
	}
}

reset :: proc(a: Allocator) {
	free_all(a)
}

list_in_arena :: proc(a: Allocator) -> int {
	list: List
	for i := 0; i < 3; i += 1 {
		push(&list, i, a)
		reset(a)
		list = zero_list()
	}
	push(&list, 1, a)
	free_all(a)
	list.first = nil
	return list.count
}

// `owns` without `from` can be used for memory from any allocator.
init :: proc(node: ^Node) {
	node.next = nil
}

init_all :: proc(node, other: ^Node, a: Allocator) {
	init(node)
	init(other)
	x: Node
	init(&x)
	free(node, a)
}

same :: proc(node: ^Node) -> ^Node {
	return node
}

returned_with_ownership :: proc(node: ^Node, a: Allocator) {
	x: Node
	y := same(&x)
	if y == &x {
		y.next = node
		y.next.value = 1
	}
}

loop_with_pointer :: proc(a: Allocator) {
	list: List
	p := &list
	for i := 0; i < 3; i += 1 {
		push(p, i, a)
	}
	push(&list, 1, a)
}

stop_early :: proc(count: int, a: Allocator) -> int {
	list: List
	for i := 0; i < count; i += 1 {
		if i == 5 {
			break
		}
		if i == 7 {
			return list.count
		}
		push(&list, i, a)
	}
	return list.count
}

// Allocators from the contract of a caller are known again when the ownership returns.
freed_after_call :: proc(p: ^Node, a: Allocator) {
	init(p)
	free(p, a)
}
