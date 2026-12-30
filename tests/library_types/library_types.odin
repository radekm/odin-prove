// The program names neither `match.Matcher` nor types of its fields.
package library_types

import "base:runtime"
import "core:strings"
import "core:text/match"

Allocator :: runtime.Allocator

// It has the same name as the type of `match.Matcher.err`.
Error :: struct {
	text: ^int,
}

count_words :: proc(s: string) -> int {
	matcher := match.matcher_init(s, "%a+") // UNPROVED: the contract of `text_match.matcher_init` is trusted
	count := 0
	for {
		word, _, ok := match.matcher_match_iter(&matcher) // UNPROVED: the contract of `text_match.matcher_match_iter` is trusted
		if !ok {
			break
		}
		if word[0] != 'x' {
			count += 1
		}
	}
	return count + matcher.offset
}

first_capture :: proc(s: string) -> int {
	matcher := match.matcher_init(s, "(%a)")
	captures := match.matcher_captures_slice(&matcher) // UNPROVED: the contract of `text_match.matcher_captures_slice` is trusted
	return captures[0].byte_start if len(captures) > 0 else 0
}

freed_haystack :: proc(s: string, a: Allocator) {
	text := strings.clone(s, a) // UNPROVED: the contract of `strings.clone` is trusted
	matcher := match.matcher_init(text, "%a+")
	delete(text, a)
	_ = matcher.pattern[0]
	_ = matcher.haystack[0] // ERROR: `matcher.haystack[0]` isn't proved to be in live memory
}

own_error :: proc(e: ^Error) -> int {
	return e.text^
}
