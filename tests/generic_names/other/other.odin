package other

// It differs from the one in `generic_names`.
Node :: struct($K, $V: typeid) {
	value: V,
	key:   K,
	next:  ^Node(K, V),
}

Cache :: struct($K, $V: typeid) {
	first:  ^Node(K, V),
	hidden: ^Hidden(V, 2),
}

// It isn't the parameter of `Hidden`.
X :: struct {
	number: int,
}

Values :: []X

Hidden :: struct($X: typeid, $N: int) {
	others: Values,
	values: [N + 1]X,
	next:   ^Hidden(N = N, X = X),
	deeper: ^Deeper([]X),
}

Deeper :: struct($V: typeid, $N := 2) {
	value: V,
	count: [N]int,
}

// The one in `generic_names` isn't generic.
Queue :: struct($T: typeid) {
	items: []T,
}
