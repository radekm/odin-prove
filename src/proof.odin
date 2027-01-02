package odin_prove

import "core:odin/tokenizer"
import "core:slice"
import "core:strconv"
import "core:strings"

Proofs :: struct {
	predicates: map[string]^Predicate,
	procs:      map[string]^Proc_Proof,

	bound:         [dynamic]^Predicate, // generic ones are there separately for each use with different types
	checked_count: int, // how many of `bound` were checked by `check_predicates`
}

Predicate :: struct {
	pos:    tokenizer.Pos,
	name:   string, // empty for the body of `each`, see `Element_Range`
	index:  int, // order of declaration in the package
	params: []Variable, // `Param` paths in `body` refer to them
	body:   ^Assertion,

	instances: map[string]^Predicate, // by `instance.text`, only for a generic predicate, whose own `body` is never bound
	instance:  ^Instance, // only `text` is set, nil when the predicate isn't an instance
	failed:    bool, // the instance is wrong, it was reported
}

Proc_Proof :: struct {
	pos:       tokenizer.Pos,
	name:      string, // nested procedures have names of the outer ones too: `outer.inner`
	trusted:   bool,
	contracts: []Contract,
	loops:     []Loop_Proof,
}

Contract_Kind :: enum {
	Requires,
	Ensures,
	Borrows, // both
}

Contract :: struct {
	kind:      Contract_Kind,
	pos:       tokenizer.Pos,
	assertion: ^Assertion,
}

Loop_Proof :: struct {
	pos:        tokenizer.Pos,
	number:     int, // from 1 in the order of the source code, 0 when `label` is used
	label:      string,
	invariants: []^Assertion,
}

Assertion_Kind :: enum {
	Owns, // `values` are the memory and its allocator, if any
	In, // `values` are the memory and its allocator
	Live, // memory which the caller keeps live during the call, or `p via x`, then `x` is `values[1]`
	Equal,
	Not_Equal,
	Less, // this one and the next three compare only integers
	Less_Equal,
	Greater,
	Greater_Equal,
	True, // `values[0]` is a boolean
	False, // likewise
	Arena,
	Predicate,
	Each, // the only one of `parts` holds for all elements of `values[0]`
	And, // memory owned by different `parts` is different
	Or, // all `parts` but the last one are comparisons or booleans, the last one holds when none of them does
}

Assertion :: struct {
	kind:           Assertion_Kind,
	pos:            tokenizer.Pos,
	values:         []Path,
	parts:          []^Assertion,
	predicate_name: string,
	predicate:      ^Predicate, // set by `bind_assertion`
	element_name:   string, // for `Each`
	depth:          int, // number of `each` outside of this one, for `Each`, set by `bind_assertion`
	low, high:      ^Path, // of `each x in xs[low:high]`, nil when it isn't written
	owns_elements:  bool, // the body holds for each element separately, see `Element_Range`, set by `bind_assertion`
	is_implication: bool, // `Or` written as `A and B ==> C`, the parts are `!A`, `!B` and `C`
	returned:       ^Returned_Memory, // set by `check_live_sources`
}

// For `p via x` in `ensures`, where the caller gets some memory of `x` back. It depends only on the contract, so the procedure
// and its callers use the same one. The procedure proves that `p` is in this memory and the caller borrows all of it. It
// isn't enough to look for memory reachable from `x` on both sides, because they know different things about `x`.
Returned_Memory :: struct {
	assertions: []^Assertion, // from `ensures` and `borrows`, they say something about `x` or pointers in it
	allocators: []Path, // from `x in a` in `requires`
	places:     []int, // live parameters in `x`, indices to the result of `live_places`
}

CONDITIONS :: bit_set[Assertion_Kind]{.Equal, .Not_Equal, .Less, .Less_Equal, .Greater, .Greater_Equal, .True, .False}

// Fails for assertions other than `CONDITIONS`.
opposite_kind :: proc(kind: Assertion_Kind) -> (opposite: Assertion_Kind, ok: bool) {
	#partial switch kind {
	case .Equal:
		return .Not_Equal, true
	case .Not_Equal:
		return .Equal, true
	case .Less:
		return .Greater_Equal, true
	case .Less_Equal:
		return .Greater, true
	case .Greater:
		return .Less_Equal, true
	case .Greater_Equal:
		return .Less, true
	case .True:
		return .False, true
	case .False:
		return .True, true
	}
	return
}

// Only for assertions which aren't bound yet.
clone_assertion :: proc(assertion: ^Assertion) -> ^Assertion {
	clone := new_clone(assertion^)
	clone.values = slice.clone(assertion.values)
	clone.parts = slice.clone(assertion.parts)
	for &part in clone.parts {
		part = clone_assertion(part)
	}
	for bound in ([]^^Path{&clone.low, &clone.high}) {
		if bound^ != nil {
			bound^ = new_clone(bound^^)
		}
	}
	return clone
}

clone_proof :: proc(proof: ^Proc_Proof) -> ^Proc_Proof {
	clone := new_clone(proof^)
	clone.contracts = slice.clone(proof.contracts)
	for &contract in clone.contracts {
		contract.assertion = clone_assertion(contract.assertion)
	}
	clone.loops = slice.clone(proof.loops)
	for &loop in clone.loops {
		loop.invariants = slice.clone(loop.invariants)
		for &invariant in loop.invariants {
			invariant = clone_assertion(invariant)
		}
	}
	return clone
}

Path_Root :: enum {
	Unbound,
	Nil,
	Empty_String,
	Param, // `index` is the order in the procedure or the predicate
	Result, // likewise
	Local, // `index` is the entity
	Element, // of `array`, `index` is `depth` of its `each`
	Number, // `index` is the value, constants are bound to it too
	Position, // the index of the element with which the loop continues, or the number in `for i in low ..< high`
}

Path_Qualifier :: enum {
	None, // the name means the same as in the code
	Param, // `param(name)`
	Result, // `return(name)` or `return(0)`
	Index, // `index(x)`, the position of a loop `for x in xs`
}

Path :: struct {
	pos:       tokenizer.Pos,
	name:      string,
	qualifier: Path_Qualifier,
	steps:     []string, // names of fields or `^`
	is_old:    bool, // `old(...)`, the value from the beginning of the procedure
	is_length: bool, // `len(...)`, only in comparisons, `low` and `high`

	// set by `bind_assertion`
	root:  Path_Root,
	index: int,
	array: ^Path, // a slice too, nil for other roots than `Element`
	types: []string, // of the root and after each step
}

Token :: struct {
	pos:  tokenizer.Pos,
	text: string, // empty at the end of the file
}

is_name_byte :: proc(c: u8) -> bool {
	switch c {
	case 'a' ..= 'z', 'A' ..= 'Z', '0' ..= '9', '_', 0x80 ..= 0xff:
		return true
	}
	return false
}

// The grammar is in `docs/en/proofs.md`. Reports the first syntax error.
parse_proofs :: proc(p: ^Program, proofs: ^Proofs, file_name, src: string) -> (ok: bool) {
	Parser :: struct {
		program: ^Program,
		tokens:  [dynamic]Token,
		index:   int,
	}

	is_name :: proc(s: string) -> bool {
		if s == "" || s == "in" || s == "proc" || '0' <= s[0] && s[0] <= '9' {
			return false
		}
		return is_name_byte(s[0])
	}
	is_qualifier :: proc(s: string) -> bool {
		return s == "param" || s == "return" || s == "old" || s == "index"
	}
	peek :: proc(q: ^Parser, distance := 0) -> string {
		return q.tokens[min(q.index + distance, len(q.tokens) - 1)].text
	}
	next :: proc(q: ^Parser) -> Token {
		token := q.tokens[q.index]
		q.index = min(q.index + 1, len(q.tokens) - 1)
		return token
	}
	fail :: proc(q: ^Parser, expected: string) {
		token := q.tokens[q.index]
		found := token.text if token.text != "" else "the end of the file"
		report(q.program, .Error, token.pos, "expected %s, found `%s`", expected, found)
	}
	expect :: proc(q: ^Parser, text: string) -> bool {
		if peek(q) != text {
			fail(q, strings.concatenate({"`", text, "`"}))
			return false
		}
		next(q)
		return true
	}
	expect_name :: proc(q: ^Parser, description: string) -> (name: string, ok: bool) {
		if !is_name(peek(q)) {
			fail(q, description)
			return
		}
		return next(q).text, true
	}
	// Types are exported without packages.
	parse_type :: proc(q: ^Parser, b: ^strings.Builder) -> (ok: bool) {
		for peek(q) == "^" || peek(q) == "[" {
			strings.write_string(b, next(q).text)
			if q.tokens[q.index - 1].text == "^" {
				continue
			}
			if peek(q) == "$" {
				strings.write_string(b, next(q).text)
				strings.write_string(b, expect_name(q, "a name") or_return)
			} else if text := peek(q); is_name(text) || text != "" && '0' <= text[0] && text[0] <= '9' { // also `dynamic`
				strings.write_string(b, next(q).text)
			}
			expect(q, "]") or_return
			strings.write_string(b, "]")
		}
		if peek(q) == "$" {
			strings.write_string(b, next(q).text)
			strings.write_string(b, expect_name(q, "a name") or_return)
			return true
		}
		type := expect_name(q, "a type") or_return
		if peek(q) == "." {
			next(q)
			type = expect_name(q, "a type") or_return
		}
		strings.write_string(b, type)
		if peek(q) != "(" {
			return true
		}
		strings.write_string(b, next(q).text)
		for is_first := true; is_first || peek(q) != ")"; is_first = false {
			if !is_first {
				expect(q, ",") or_return
				strings.write_string(b, ", ")
			}
			if text := peek(q); text != "" && '0' <= text[0] && text[0] <= '9' {
				strings.write_string(b, next(q).text)
			} else {
				parse_type(q, b) or_return
			}
		}
		strings.write_string(b, next(q).text)
		return true
	}
	parse_path :: proc(q: ^Parser) -> (path: Path, ok: bool) {
		pos := q.tokens[q.index].pos
		path.pos = pos
		if peek(q) == `""` {
			path.name = next(q).text
			return path, true
		}
		path.name = expect_name(q, "a value") or_return
		if peek(q) == "(" {
			next(q)
			switch path.name {
			case "old":
				path = parse_path(q) or_return
				if path.is_old {
					report(q.program, .Error, path.pos, "`old` is already used outside")
					return
				}
				expect(q, ")") or_return
				if peek(q) == "^" || peek(q) == "." {
					report(q.program, .Error, q.tokens[q.index].pos, "`%s` must be inside `old`", peek(q))
					return
				}
				path.pos, path.is_old = pos, true
				return path, true
			case "param":
				path.qualifier = .Param
				path.name = expect_name(q, "a name of a parameter") or_return
			case "return":
				path.qualifier = .Result
				if text := peek(q); text != "" && '0' <= text[0] && text[0] <= '9' {
					path.name = next(q).text
				} else {
					path.name = expect_name(q, "a name or a number of a result") or_return
				}
			case "index":
				path.qualifier = .Index
				path.name = expect_name(q, "a variable of the loop") or_return
			case:
				q.index -= 1
				fail(q, "a value without arguments")
				return
			}
			expect(q, ")") or_return
		}
		steps: [dynamic]string
		for {
			switch peek(q) {
			case "^":
				append(&steps, next(q).text)
				continue
			case ".":
				next(q)
				append(&steps, expect_name(q, "a name of a field") or_return)
				continue
			}
			break
		}
		path.steps = steps[:]
		return path, true
	}
	// Parses a path, a number or `len(...)`.
	parse_value :: proc(q: ^Parser) -> (value: Path, ok: bool) {
		text := peek(q)
		pos := q.tokens[q.index].pos
		if text == "len" && peek(q, 1) == "(" {
			next(q)
			next(q)
			value = parse_path(q) or_return
			if value.name == `""` {
				report(q.program, .Error, value.pos, "`len` of a literal can't be used, write the number")
				return
			}
			expect(q, ")") or_return
			value.pos, value.is_length = pos, true
			return value, true
		}
		if text == "-" {
			next(q)
			text = peek(q)
		}
		if text == "" || text[0] < '0' || text[0] > '9' {
			if pos != q.tokens[q.index].pos {
				fail(q, "a number")
				return
			}
			return parse_path(q)
		}
		if pos != q.tokens[q.index].pos {
			text = strings.concatenate({"-", text})
		}
		number, is_number := strconv.parse_int(text, 10)
		if !is_number {
			fail(q, "a decimal number")
			return
		}
		next(q)
		value = {pos = pos, name = text, root = .Number, index = number}
		value.types = slice.clone([]string{"untyped integer"})
		return value, true
	}
	parse_bound :: proc(q: ^Parser) -> (bound: ^Path, ok: bool) {
		if peek(q) == "]" || peek(q) == ":" {
			return nil, true
		}
		return new_clone(parse_value(q) or_return), true
	}
	parse_assertion :: proc(q: ^Parser) -> (assertion: ^Assertion, ok: bool) {
		alternatives: [dynamic]^Assertion
		first_pos := q.tokens[q.index].pos
		for {
			parts: [dynamic]^Assertion
			pos := q.tokens[q.index].pos
			for {
				append(&parts, parse_atom(q) or_return)
				if peek(q) != "and" {
					break
				}
				next(q)
			}
			append(&alternatives, parts[0] if len(parts) == 1 else new_clone(Assertion{kind = .And, pos = pos, parts = parts[:]}))
			if peek(q) != "or" {
				break
			}
			next(q)
		}
		if peek(q) == "==>" {
			left := alternatives[0]
			conditions := left.parts if left.kind == .And else alternatives[:]
			for condition in conditions {
				opposite, is_condition := opposite_kind(condition.kind)
				if len(alternatives) > 1 || !is_condition {
					report(q.program, .Error, first_pos,
					       "only comparisons and booleans joined by `and` can be on the left side of `==>`")
					return
				}
				condition.kind = opposite
			}
			next(q)
			parts := slice.clone_to_dynamic(conditions)
			append(&parts, parse_assertion(q) or_return)
			return new_clone(Assertion{kind = .Or, pos = first_pos, parts = parts[:], is_implication = true}), true
		}
		if len(alternatives) == 1 {
			return alternatives[0], true
		}
		for alternative in alternatives[:len(alternatives) - 1] {
			if alternative.kind not_in CONDITIONS {
				report(q.program, .Error, alternative.pos, "only a comparison or a boolean can be on the left side of `or`")
				return
			}
		}
		return new_clone(Assertion{kind = .Or, pos = first_pos, parts = alternatives[:]}), true
	}
	parse_atom :: proc(q: ^Parser) -> (assertion: ^Assertion, ok: bool) {
		assertion = new(Assertion)
		assertion.pos = q.tokens[q.index].pos
		values: [dynamic]Path
		switch {
		case peek(q) == "(":
			next(q)
			assertion = parse_assertion(q) or_return
			expect(q, ")") or_return
			return assertion, true

		case peek(q) == "owns" && is_name(peek(q, 1)):
			next(q)
			assertion.kind = .Owns
			append(&values, parse_path(q) or_return)
			if peek(q) == "from" {
				next(q)
				append(&values, parse_path(q) or_return)
			}

		case peek(q) == "live" && is_name(peek(q, 1)):
			next(q)
			assertion.kind = .Live
			append(&values, parse_path(q) or_return)
			if peek(q) == "from" {
				report(q.program, .Error, q.tokens[q.index].pos, "`from` can be used only with `owns`, write `p via x` here")
				return
			}

		case peek(q) == "each" && is_name(peek(q, 1)) && peek(q, 2) == "in":
			next(q)
			assertion.kind = .Each
			assertion.element_name = next(q).text
			next(q)
			append(&values, parse_path(q) or_return)
			if peek(q) == "[" {
				next(q)
				assertion.low = parse_bound(q) or_return
				expect(q, ":") or_return
				assertion.high = parse_bound(q) or_return
				expect(q, "]") or_return
			}
			expect(q, ":") or_return
			assertion.parts = slice.clone([]^Assertion{parse_atom(q) or_return})

		case peek(q) == "!":
			next(q)
			assertion.kind = .False
			append(&values, parse_path(q) or_return)

		case is_name(peek(q)) && peek(q, 1) == "(" && !is_qualifier(peek(q)) && peek(q) != "len":
			assertion.predicate_name = next(q).text
			assertion.kind = .Arena if assertion.predicate_name == "arena" else .Predicate
			next(q)
			for peek(q) != ")" {
				if len(values) > 0 {
					expect(q, ",") or_return
				}
				append(&values, parse_path(q) or_return)
			}
			next(q)

		case:
			append(&values, parse_value(q) or_return)
			is_comparison := true
			switch peek(q) {
			case "==":
				assertion.kind = .Equal
			case "!=":
				assertion.kind = .Not_Equal
			case "<":
				assertion.kind = .Less
			case "<=":
				assertion.kind = .Less_Equal
			case ">":
				assertion.kind = .Greater
			case ">=":
				assertion.kind = .Greater_Equal
			case:
				is_comparison = false
			}
			if is_comparison {
				next(q)
				append(&values, parse_value(q) or_return)
				if text := peek(q); text == "<" || text == "<=" || text == ">" || text == ">=" {
					report(q.program, .Error, q.tokens[q.index].pos, "comparisons can't be chained, use `and`")
					return
				}
				break
			}
			if values[0].root == .Number || values[0].is_length {
				fail(q, "a comparison")
				return
			}
			switch peek(q) {
			case "in":
				assertion.kind = .In
			case "via":
				assertion.kind = .Live
			case "", ")", "and", "or", "==>", "requires", "ensures", "borrows", "loop", "invariant", "proc", "predicate", "trusted":
				assertion.kind, assertion.values = .True, values[:]
				return assertion, true
			case:
				fail(q, "`in`, `via` or a comparison")
				return
			}
			next(q)
			append(&values, parse_path(q) or_return)
		}
		assertion.values = values[:]
		return assertion, true
	}

	q := &Parser{program = p}
	line, line_start := 1, 0
	for i := 0; i < len(src); {
		start := i
		switch c := src[i]; {
		case c == '\n':
			i += 1
			line, line_start = line + 1, i
			continue
		case c == ' ' || c == '\t' || c == '\r':
			i += 1
			continue
		case strings.has_prefix(src[i:], "//"):
			for i < len(src) && src[i] != '\n' {
				i += 1
			}
			continue
		case is_name_byte(c):
			for i < len(src) && is_name_byte(src[i]) {
				i += 1
			}
		case strings.has_prefix(src[i:], "==>"):
			i += 3
		case strings.has_prefix(src[i:], "==") || strings.has_prefix(src[i:], "!=") || strings.has_prefix(src[i:], "<=") ||
		     strings.has_prefix(src[i:], ">=") || strings.has_prefix(src[i:], `""`):
			i += 2
		case:
			i += 1
		}
		append(&q.tokens, Token{{file_name, start, line, start - line_start + 1}, src[start:i]})
	}
	append(&q.tokens, Token{{file_name, len(src), line, len(src) - line_start + 1}, ""})

	for peek(q) != "" {
		if peek(q) == "predicate" {
			next(q)
			predicate := new(Predicate)
			predicate.pos = q.tokens[q.index].pos
			predicate.name = expect_name(q, "a name of the predicate") or_return
			predicate.index = len(proofs.predicates)
			expect(q, "(") or_return
			params: [dynamic]Variable
			for peek(q) != ")" {
				if len(params) > 0 {
					expect(q, ",") or_return
				}
				param: Variable
				param.name = expect_name(q, "a name of a parameter") or_return
				expect(q, ":") or_return
				type := strings.builder_make()
				parse_type(q, &type) or_return
				param.type = strings.to_string(type)
				append(&params, param)
			}
			next(q)
			expect(q, ":") or_return
			predicate.params = params[:]
			predicate.body = parse_assertion(q) or_return
			if is_qualifier(predicate.name) || predicate.name == "len" {
				report(p, .Error, predicate.pos, "`%s` can't be a name of a predicate", predicate.name)
				return false
			}
			if predicate.name == "arena" || predicate.name in proofs.predicates {
				report(p, .Error, predicate.pos, "predicate `%s` already exists", predicate.name)
				return false
			}
			proofs.predicates[predicate.name] = predicate
			continue
		}

		proof := new(Proc_Proof)
		if peek(q) == "trusted" {
			next(q)
			proof.trusted = true
		}
		if peek(q) != "proc" {
			fail(q, "`proc`" if proof.trusted else "`predicate`, `proc` or `trusted proc`")
			return false
		}
		next(q)
		proof.pos = q.tokens[q.index].pos
		proof.name = expect_name(q, "a name of the procedure") or_return
		for peek(q) == "." {
			next(q)
			proof.name = strings.concatenate({proof.name, ".", expect_name(q, "a name of the procedure") or_return})
		}
		expect(q, ":") or_return

		contracts: [dynamic]Contract
		contracts_loop: for {
			contract := Contract{pos = q.tokens[q.index].pos}
			switch peek(q) {
			case "requires":
				contract.kind = .Requires
			case "ensures":
				contract.kind = .Ensures
			case "borrows":
				contract.kind = .Borrows
			case:
				break contracts_loop
			}
			next(q)
			contract.assertion = parse_assertion(q) or_return
			append(&contracts, contract)
		}
		proof.contracts = contracts[:]

		loops: [dynamic]Loop_Proof
		for peek(q) == "loop" {
			next(q)
			loop := Loop_Proof{pos = q.tokens[q.index].pos}
			if text := peek(q); text != "" && '0' <= text[0] && text[0] <= '9' {
				for c in text {
					if c < '0' || c > '9' || loop.number > 1_000_000 {
						fail(q, "a number or a label of the loop")
						return false
					}
					loop.number = loop.number * 10 + int(c - '0')
				}
				next(q)
			} else {
				loop.label = expect_name(q, "a number or a label of the loop") or_return
			}
			expect(q, ":") or_return
			invariants: [dynamic]^Assertion
			for len(invariants) == 0 || peek(q) == "invariant" {
				expect(q, "invariant") or_return
				append(&invariants, parse_assertion(q) or_return)
			}
			loop.invariants = invariants[:]
			append(&loops, loop)
		}
		proof.loops = loops[:]

		if proof.name in proofs.procs {
			report(p, .Error, proof.pos, "procedure `%s` already has a proof", proof.name)
			return false
		}
		proofs.procs[proof.name] = proof
	}
	return true
}
