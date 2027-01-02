package shared_structures_errors

import "base:runtime"

Allocator :: runtime.Allocator

Item :: struct {
	name: string,
	link: ^Item,
	tags: [2]string,
	size: Size,
}

Size :: struct {
	unit:  string,
	value: int,
}

With_Map :: struct {
	name:  string,
	names: map[int]string,
}

store :: proc(item: Item, a: Allocator) -> ^Item {
	p := new(Item, a)
	if p != nil {
		p^ = item
	}
	return p
}

other_field :: proc(item: Item, unit: string, a: Allocator) {
	changed := item
	changed.size.unit = unit
	store(changed, a) // ERROR: `store` requires `item in a`, but `changed.size.unit in a` isn't proved
}

other_element :: proc(item: Item, tag: string, a: Allocator) {
	changed := item
	changed.tags[1] = tag
	store(changed, a) // ERROR: `store` requires `item in a`
}

other_allocator :: proc(item: Item, a, b: Allocator) {
	store(item, b) // ERROR: `store` requires `item in a`
}

after_reset :: proc(item: Item, a: Allocator) -> int {
	free_all(a)
	return len(item.name) + int(item.tags[0][0]) // ERROR: `item.tags[0][0]` isn't proved to be in live memory
}

nested_after_reset :: proc(item: Item, a: Allocator) -> u8 {
	free_all(a)
	return item.size.unit[0] // ERROR: `item.size.unit[0]` isn't proved to be in live memory
}

// The owned node is moved to the arena.
moved :: proc(a: Allocator) {
	link := new(Item, a)
	if link == nil {
		return
	}
	store({link = link}, a)
	free(link, a) // ERROR: `free(link, a)` needs `owns link from a`, which isn't proved
}

changed :: proc(item: ^Item, name: string, a: Allocator) {
	item.name = name
} // ERROR: `changed` ensures `owns item and item^ in a`, but `name in a` isn't proved

// What is in the structure is from another arena.
move_boxed :: proc(item: ^Item, a, b: Allocator) -> ^Item {
	return item // ERROR: `item in b` needs the same for all its pointers, but `item.name in b` isn't proved
}

use_boxed :: proc(item: ^Item, a, b: Allocator) -> int {
	free_all(a)
	count := name_length(item) // ERROR: `name_length` needs live memory in `item` and everything reachable from it
	free(item, b)
	return count
}

name_length :: proc(item: ^Item) -> int {
	return len(item.name)
}

map_result :: proc() -> With_Map {
	return {} // UNPROVED: `map_result` isn't verified, value of type `map[int]string` in memory which is `in context.allocator` // `return in context.allocator`
}

freed :: proc(item: Item, a: Allocator) {
	if item.link != nil {
		free(item.link, a) // ERROR: `free(item.link, a)` needs `owns item.link from a`
	}
}

elements :: proc(items: []Item, a, b: Allocator) -> int {
	count := len(items[0].name) + int(items[0].name[0])
	free_all(b)
	count += int(items[0].name[0]) // ERROR: isn't proved to be in live memory
	return count
}
