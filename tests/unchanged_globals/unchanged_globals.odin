#+feature using-stmt
package unchanged_globals

import "base:runtime"

Allocator :: runtime.Allocator

Inner :: struct {
	names: []string,
}

Config :: struct {
	inner:   Inner,
	pointer: ^Inner,
	count:   int,
}

unchanged := []string{"a", "b"}
elements_changed := []string{"a", "b"}
structure := Config{inner = {{"a", "b"}}}
counter: int

assigned := []string{"a", "b"}
assigned_with_others := []string{"a", "b"}
assigned_by_trusted := []string{"a", "b"}
assigned_by_unproved := []string{"a", "b"}
assigned_by_nested := []string{"a", "b"}
assigned_in_another_file := []string{"a", "b"}
pointed := []string{"a", "b"}
pointed_by_global := []string{"a", "b"}
pointer_to_global := &pointed_by_global
field_assigned := Config{inner = {{"a", "b"}}}
field_pointed := Config{inner = {{"a", "b"}}}
whole_assigned := Config{inner = {{"a", "b"}}}
used_by_using := Config{inner = {{"a", "b"}}}
inner_of_pointer := Inner{{"a", "b"}}
with_pointer := Config{pointer = &inner_of_pointer}

change :: proc() {
	counter += 1
	assigned = nil
	field_assigned.inner.names = nil
	(whole_assigned) = {} // ERROR: expression isn't supported yet
	counter, assigned_with_others = 1, nil
}

change_through_pointers :: proc() {
	p := &pointed
	p^ = nil
	pointer_to_global^ = nil
	with_pointer.pointer.names = nil
	q := &field_pointed.inner // ERROR: only addresses of whole variables are supported yet
	q.names = nil
}

change_elements :: proc() {
	elements_changed[0] = "c" // ERROR: expression isn't supported yet
	for &x in elements_changed { // ERROR: only `for x in slice` is supported yet
		x = "d"
	}
	_ = elements_changed[1:] // ERROR: expression isn't supported yet
}

change_trusted :: proc() {
	assigned_by_trusted = nil
}

change_unproved :: proc() {
	assigned_by_unproved = nil
	when true { // ERROR: statement isn't supported yet
	}
	using used_by_using // ERROR: statement isn't supported yet
	inner.names = nil // ERROR: this global variable isn't supported yet: `inner`
}

outer :: proc() {
	nested :: proc() {
		assigned_by_nested = nil
	}
	nested()
}

without_copy :: proc(a: Allocator) -> int {
	total := 0
	for name in unchanged {
		if name != "" {
			total += 1
		}
		counter += 1
		change()
		change_through_pointers()
	}
	for _ in elements_changed {
		change()
	}
	for _ in structure.inner.names {
		change()
	}
	for _ in (unchanged) {
		free_all(a)
	}
	return total
}

changed :: proc() {
	for _ in assigned { // ERROR: `assigned` may be changed in the loop
		change()
	}
}

changed_with_others :: proc() {
	for _ in assigned_with_others { // ERROR: `assigned_with_others` may be changed in the loop
		change()
	}
}

changed_by_trusted :: proc() {
	for _ in assigned_by_trusted { // ERROR: `assigned_by_trusted` may be changed in the loop
		change_trusted()
	}
}

changed_by_unproved :: proc() {
	for _ in assigned_by_unproved { // ERROR: `assigned_by_unproved` may be changed in the loop
		change_unproved()
	}
}

changed_by_nested :: proc() {
	for _ in assigned_by_nested { // ERROR: `assigned_by_nested` may be changed in the loop
		outer()
	}
}

changed_in_another_file :: proc() {
	for _ in assigned_in_another_file { // ERROR: `assigned_in_another_file` may be changed in the loop
		change_in_another_file()
	}
}

changed_through_pointer :: proc() {
	for _ in pointed { // ERROR: `pointed` may be changed in the loop
		change_through_pointers()
	}
}

changed_through_pointer_in_global :: proc() {
	for _ in pointed_by_global { // ERROR: `pointed_by_global` may be changed in the loop
		pointer_to_global^ = nil
	}
}

changed_field :: proc() {
	for _ in field_assigned.inner.names { // ERROR: `field_assigned.inner.names` may be changed in the loop
		change()
	}
}

changed_through_pointer_to_field :: proc() {
	for _ in field_pointed.inner.names { // ERROR: `field_pointed.inner.names` may be changed in the loop
		change_through_pointers()
	}
}

changed_structure :: proc() {
	for _ in whole_assigned.inner.names { // ERROR: `whole_assigned.inner.names` may be changed in the loop
		change()
	}
}

changed_by_using :: proc() {
	for _ in used_by_using.inner.names { // ERROR: `used_by_using.inner.names` may be changed in the loop
		change_unproved()
	}
}

// Only the pointer is unchanged.
read_through_pointer :: proc() {
	for _ in with_pointer.pointer.names { // ERROR: `with_pointer.pointer.names` may be changed in the loop
		change_through_pointers()
	}
}

changed_directly :: proc() {
	p := &whole_assigned
	for _ in p.inner.names { // ERROR: `p.inner.names` may be changed in the loop
		counter = 1
	}
}
