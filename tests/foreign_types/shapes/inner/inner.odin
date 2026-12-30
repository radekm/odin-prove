package inner

EXTRA :: 1

Pointer :: ^Pointed

Pointed :: struct {
	value: ^int,
}

Item :: struct {
	name: string,
	next: ^Item,
}
