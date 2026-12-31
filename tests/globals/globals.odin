package globals

import "base:runtime"
import "core:os"

Allocator :: runtime.Allocator

Node :: struct {
	next:  ^Node,
	name:  string,
	value: int,
}

Config :: struct {
	name:    string,
	verbose: bool,
	node:    ^Node,
}

counter: int
first, second: ^Node
root := Node{&leaf, "root", 1}
leaf: Node
names := []string{"a", "b"}
config: Config
@(private)
hidden := "hidden"
other := &counter
unknown: map[string]int
from_other_package := os.args // it isn't used, so it isn't an error
foreign {
	external: ^Node
}

numbers :: proc() -> int {
	counter += 1
	config.verbose = !config.verbose
	other^ = 2
	p := &counter
	p^ += 1
	return counter
}

pointers :: proc() {
	first = &leaf
	second = first
	first.next = second
	if first != nil {
		first = first.next
	}
	config = Config_of(&root)
	config.node.next.value = 1
	config.name = "x"
	config.name = hidden
	node := &root
	node^ = leaf
	other = &counter
}

Config_of :: proc(node: ^Node) -> Config {
	config: Config
	config.node, config.name = node, "name"
	return config
}

// Any procedure can change it.
unknown_value :: proc(p: ^Node, a: Allocator) {
	if counter == 1 {
		free(p, a)
	}
	if counter == 1 {
		free(p, a) // ERROR: `free(p, a)` needs `owns p from a`, which isn't proved
	}
}

passed :: proc(a: Allocator) -> int {
	free_all(a)
	total := sum(first) + sum(&root)
	if found := last(&root); found != nil {
		found.value = 1
		first = found
	}
	return total
}

sum :: proc(node: ^Node) -> int {
	total := 0
	for n := node; n != nil; n = n.next {
		total += n.value
	}
	return total
}

last :: proc(node: ^Node) -> ^Node {
	return node.next
}

in_loop :: proc(a: Allocator) {
	n := &root
	for i := 0; i < 3; i += 1 {
		n = n.next // ERROR: `n.next` isn't proved to be in live memory
		if n == nil {
			n = first
		}
	}
}

walked :: proc() {
	last: ^Node
	start := &root
	for n := start; n != nil; n = n.next {
		n.value += 1
		last = n
		first = n
	}
	first = last // ERROR: `first` is in a global variable
}

each_name :: proc(a: Allocator) {
	names := names
	for name in names {
		_ = name
		counter += 1
	}
}

strings_in_arena :: proc(n: ^Node, a: Allocator) {
	n.name = config.name
	n.name = hidden
	n.next = &leaf // ERROR: `n.next` is in memory from `a`, so it can contain only pointers `in a`, but `&leaf in a` isn't proved
}

pointer_from_global :: proc(n: ^Node, a: Allocator) {
	n.next = first // ERROR: `n.next` is in memory from `a`, so it can contain only pointers `in a`
}

heap_pointer :: proc(a: Allocator) {
	first = new(Node, a) // ERROR: `first` is in a global variable, so it can contain only pointers to memory which is never freed, but
}

stored_through_pointer :: proc(p: ^Node, a: Allocator) {
	q := &config
	q.node = &root
	q.node = p // ERROR: `q.node` is in a global variable, so it can contain only pointers to memory which is never freed, but `p is never freed` isn't proved
}

live_pointer :: proc(p: ^Node) {
	first = p // ERROR: `first` is in a global variable
}

live_name :: proc(name: string) {
	config.name = name // ERROR: `config.name` is in a global variable
}

variable_pointer :: proc() {
	node: Node
	root.next = &node // ERROR: `root.next` is in a global variable
}

whole_structure :: proc(config_: Config) {
	config = config_ // ERROR: `config` is in a global variable
}

freed :: proc(a: Allocator) {
	free(&root, a) // ERROR: `free(&root, a)` needs `owns &root from a`, which isn't proved
}

take :: proc(p: ^Node) {
	p.next = nil
}

owned :: proc() {
	take(&root) // ERROR: `take` requires `owns p`, but `owns &root` isn't proved
}

not_supported :: proc() {
	_ = external // ERROR: this global variable isn't supported yet: `external`
	_ = from_other_package // ERROR: this global variable isn't supported yet
	_ = os.args // ERROR: expression isn't supported yet: `os.args`
}

changed_slice :: proc() {
	for name in names { // ERROR: `names` may be changed in the loop
		_ = name
		clear_names()
	}
}

clear_names :: proc() {
	names = nil
}
