package shared_structures

import "base:runtime"
import "core:strings"

Allocator :: runtime.Allocator

Item :: struct {
	name:  string,
	link:  ^Item,
	count: int,
	tags:  [2]string,
	size:  Size,
}

Size :: struct {
	unit:  string,
	value: int,
}

Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

push :: proc(first: ^Node($T), value: T, a: Allocator) -> ^Node(T) {
	n := new(Node(T), a)
	if n == nil {
		return first
	}
	n^ = {value, first}
	return n
}

destroy :: proc(first: ^Node($T), a: Allocator) -> (value: T) {
	n := first
	for n != nil {
		value = n.value
		next := n.next
		free(n, a)
		n = next
	}
	return
}

use_items :: proc(name: string, a: Allocator) -> string {
	first: ^Node(Item)
	first = push(first, Item{name = name, tags = {"x", name}}, a)
	first = push(first, Item{size = {"kg", 1}}, a)
	item := destroy(first, a)
	return item.size.unit
}

// Values which aren't generic.
make_item :: proc(name: string, a: Allocator) -> Item {
	link := new(Item, a)
	if link != nil {
		link.name = strings.clone(name, a) // UNPROVED: the contract of `strings.clone` is trusted
	}
	return {name = strings.clone(name, a), link = link}
}

store_item :: proc(item: Item, a: Allocator) -> ^Item {
	p := new(Item, a)
	if p != nil {
		p^ = item
	}
	return p
}

use_make_item :: proc(name: string, a: Allocator) -> int {
	item := make_item(name, a)
	p := store_item(item, a)
	if p == nil {
		return len(item.name)
	}
	if p.link != nil {
		return len(p.link.name)
	}
	return len(p.tags[0])
}

first_tag :: proc(tags: [2]string) -> string {
	return tags[0]
}

// Memory of the structure is owned, what it points to isn't.
rename :: proc(item: ^Item, name: string, a: Allocator) {
	item.name = name
	item.link = nil
}

use_rename :: proc(a: Allocator) -> string {
	item := make_item("x", a)
	rename(&item, "y", a)
	return item.name
}

count_names :: proc(items: []Item) -> int {
	count := 0
	for item in items {
		count += len(item.name) + len(item.tags[1])
	}
	return count
}

use_count_names :: proc(a, b: Allocator) -> int {
	items := make([]Item, 2, b)
	for &item in items {
		item = make_item("x", a)
	}
	count := count_names(items)
	delete(items, b)
	return count
}

// `n^ in a` and a predicate with a structure keep everything live.
name_of :: proc(item: ^Item) -> string {
	return item.name
}

use_boxed :: proc(item: ^Item, a, b: Allocator) -> int {
	count := len(name_of(item))
	free(item, b)
	return count
}

// Everything is from the same arena, so the whole predicate can be moved there.
move_boxed :: proc(item: ^Item, a: Allocator) -> ^Item {
	return item
}

move_nodes :: proc(first: ^Node(Item), a: Allocator) -> ^Node(Item) {
	return first
}

total :: proc(items: ^Node(Item)) -> int {
	count := 0
	for n := items; n != nil; n = n.next {
		count += len(n.value.name)
	}
	return count
}

use_total :: proc(a: Allocator) -> int {
	first: ^Node(Item)
	first = push(first, make_item("x", a), a)
	count := total(first)
	destroy(first, a)
	return count
}
