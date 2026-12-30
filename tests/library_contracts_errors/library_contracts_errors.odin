package library_contracts_errors

import "core:strings"
import "core:unicode"
import "core:unicode/utf8"

known :: proc(s: string) -> string {
	return strings.trim_space(s) // UNPROVED: the contract of `strings.trim_space` is trusted
}

not_trusted :: proc() -> bool {
	return unicode.is_symbol('+') // UNPROVED: the contract of `unicode.is_symbol` is trusted
}

wrong_name :: proc() -> bool {
	return unicode.is_title('x') || unicode.is_title('y')
}

wrong_predicate :: proc(s: string) -> bool {
	return utf8.valid_string(s)
}
