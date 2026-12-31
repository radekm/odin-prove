package owned_nothing

import "base:runtime"

Allocator :: runtime.Allocator

Text :: struct {
	name:  string,
	sizes: []int,
}

destroy :: proc(xs: []int, s: string, a: Allocator) {
	delete(xs, a)
	delete(s, a)
}

// `nil` can be passed several times, there is no memory which would have two owners.
destroy_both :: proc(xs, ys: []int, a: Allocator) {
	delete(xs, a)
	delete(ys, a)
}

use :: proc(count: int, a: Allocator) {
	destroy(nil, "", a)
	destroy_both(nil, nil, a)
	xs := make([]int, count, a)
	destroy_both(nil, xs, a)
	destroy_both(make([]int, count, a), {}, a)
}

// The caller doesn't have to know which case it is.
make_text :: proc(count: int, a: Allocator) -> (t: Text) {
	t.sizes = make([]int, count, a)
	return
}

destroy_text :: proc(t: Text, a: Allocator) {
	delete(t.sizes, a)
	delete(t.name, a)
}

use_text :: proc(a: Allocator) {
	t := make_text(3, a)
	if len(t.sizes) > 0 {
		t.sizes[0] = 1
	}
	destroy_text(t, a)
	destroy_text({}, a)
}

grow :: proc(xs: ^[]int, count: int, a: Allocator) {
	delete(xs^, a)
	xs^ = make([]int, count, a)
}

grow_in_loop :: proc(a: Allocator) {
	xs: []int
	for i in 0 ..< 5 {
		grow(&xs, i, a)
	}
	delete(xs, a)
}

first :: proc(names: []string) -> string {
	return names[0] if len(names) > 0 else ""
}

// Nothing is assumed about elements of `nil`.
use_first :: proc(a: Allocator) -> string {
	return first(nil)
}

not_nil :: proc(xs: []int, a: Allocator) {
	ys := xs
	if ys == nil {
		p: ^int
		free(p, a)
		p = new(int, a)
		free(p, a)
		free(p, a) // it can't happen
	}
	delete(ys, a)
}

use_not_nil :: proc(a: Allocator) {
	if xs := make([]int, 3, a); xs != nil {
		not_nil(xs, a)
	}
}
