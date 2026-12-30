package library_contracts

import "core:strconv"
import "core:strings"
import "core:unicode"
import "core:unicode/utf8"

upper :: proc(s: string, a := context.allocator) {
	t := strings.to_upper(s, a) // UNPROVED: the contract of `strings.to_upper` is trusted
	delete(t, a)
}

trim :: proc(s: string) -> string {
	return strings.trim_space(s) // UNPROVED: the contract of `strings.trim_space` is trusted
}

trim_freed :: proc(a := context.allocator) {
	s := strings.clone(" x", a) // UNPROVED: the contract of `strings.clone` is trusted
	t := strings.trim_space(s)
	delete(s, a)
	_ = t[0] // ERROR: `t[0]`
}

letters :: proc(s: string) -> int {
	count := 0
	for i := 0; i < len(s); {
		c, size := utf8.decode_rune_in_string(s[i:]) // UNPROVED: the contract of `utf8.decode_rune_in_string` is trusted
		if unicode.is_letter(c) { // UNPROVED: the contract of `unicode.is_letter` is trusted
			count += 1
		}
		i += size
	}
	return count
}

runes :: proc(s: string) -> int {
	return utf8.rune_count_in_string(s) // UNPROVED: the contract of `utf8.rune_count_in_string` is trusted
}

default :: proc(s: string) -> int {
	value, _ := strconv.parse_int(s) // UNPROVED: the contract of `strconv.parse_int` is trusted
	return value
}

missing :: proc(s: string) -> bool {
	return strings.has_prefix(s, "x") // ERROR: `trusted proc has_prefix:` is missing in `core/strings.proof`
}
