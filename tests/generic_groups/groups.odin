package generic_groups

Box :: struct($N: int, $T: typeid) {
	data: [N]T,
	len:  int,
}

// Called only through a group, so the export doesn't say that `N` isn't a type.
set_one :: proc(box: ^$B/Box($N, $T), i: int, x: T) {
	box.data[i] = x
	box.len = max(box.len, N)
}

set_two :: proc(box: ^Box($N, $T), xs: [2]T) {
	box.len = N
	box.data[0] = xs[0]
}

set :: proc{set_one, set_two}

// Other names of the same procedure and of the group.
store :: set_one
set_any :: set

first :: proc(box: Box(T = $T, N = 4)) -> T {
	return box.data[0]
}

use :: proc(name: string) -> int {
	box: Box(4, int)
	set(&box, 1, 2)
	set(&box, [2]int{1, 2})
	store(&box, 1, 3)
	set_any(&box, 1, 4)
	names: Box(2, string)
	store(&names, 1, name)
	return first(box)
}
