package attributes_errors

release :: proc(p: ^int) {
	free(p)
}

@(deferred_in=release)
guard :: proc(p: ^int) {
}

// `release` is called at the end of the block.
deferred :: proc(p: ^int) {
	guard(p) // ERROR: calling `guard` with attribute `deferred_in` isn't supported yet
}
