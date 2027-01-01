package generic_binding

import "base:runtime"

Allocator :: runtime.Allocator

Item :: struct {
	link: ^int,
}

Box :: struct($T: typeid) {
	value: T,
}

owned_number :: proc(x: $T, a: Allocator) {
}

owned_structure :: proc(x: $T, a: Allocator) {
}

use_owned :: proc(a: Allocator) {
	owned_number(1, a)
	owned_structure(Item{}, a)
}

takes_box :: proc(b: ^Box($T)) { // ERROR: generic type `^Box($T=int)` isn't supported yet
}

use_box :: proc() {
	b: Box(int)
	takes_box(&b) // ERROR: call with a generic or variadic parameter isn't supported yet
}

without_contract :: proc(x: $T) {
}

use_without_contract :: proc() {
	without_contract(1) // ERROR: `without_contract` has no contract
	without_contract("") // ERROR: `without_contract` has no contract
}

passed :: proc(x: $T) -> T {
	return x
}

use_passed :: proc() -> int {
	f: proc(x: int) -> int = passed // ERROR: expression isn't supported yet
	return f(1) // ERROR: call isn't supported yet
}

generic_by_value :: proc(f: proc(x: $T) -> T, x: T) -> T {
	return f(x) // ERROR: call isn't supported yet
}

use_by_value :: proc() {
	id :: proc(x: int) -> int {return x}
	_ = generic_by_value(id, 1) // ERROR: expression isn't supported yet
}

// The export writes both types as `Same`.
take_same :: proc(x: $T) { // ERROR: uses with type `Same` can't be told apart
}

use_same :: proc() {
	Same :: struct {
		p: ^int,
	}
	take_same(Same{}) // ERROR: literal of type
}

use_other_same :: proc() {
	Same :: struct {
		s: string,
	}
	x: Same
	take_same(x)
}

variadic :: proc(xs: ..$T) { // the contract is trusted
}

use_variadic :: proc() {
	variadic(1) // ERROR: call with a generic or variadic parameter isn't supported yet
	variadic(1, 2) // ERROR: call with a generic or variadic parameter
}
