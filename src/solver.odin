package odin_prove

import "core:fmt"
import "core:os"
import "core:strings"
@(require) import "core:sys/posix" // unused on Windows

// An index to `Solver.terms`. The same expression always has the same index.
Term :: distinct int

FALSE :: Term(0)
TRUE :: Term(1)

Sort :: enum {
	Bool,
	Int, // integers are unbounded, so arithmetic which can overflow must not be translated to them
}

Term_Kind :: enum {
	Constant,
	Symbol, // an unknown value
	Not,
	And,
	Equal,
	Less,
	Add, // the second argument is a constant, unless both are unknown
	Subtract,
	Field, // the address of a field, `value` is the index of the field and the argument is a pointer to the structure
}

Term_Info :: struct {
	kind:  Term_Kind,
	sort:  Sort,
	value: i128, // of a constant, `false` is 0 and `true` is 1; it makes each symbol unique
	args:  [2]Term, // unused ones are 0
}

Answer :: enum {
	Unknown, // a limit was reached or the solver failed
	Proved,
	Refuted, // there is a counterexample
}

Solver :: struct {
	terms:        [dynamic]Term_Info, // arguments precede terms which use them
	term_indices: map[Term_Info]Term,
	symbols:      int, // number of symbols since the last `rewind_symbols`
	defined:      int, // number of terms which the process already knows
	knows_fields: bool, // `field` is declared in the process
	process:      os.Process,
	input:        ^os.File, // of the process
	output:       ^os.File,
	query:        strings.Builder,
	sent:         strings.Builder, // text of the last query, empty when the process wasn't needed
	failed:       bool, // the process can't be used anymore, the reason was printed
}

// Limits of one query. `RLIMIT` counts steps of Z3, so it gives the same answers on all computers. It takes about
// a second, the timeout is only for steps which are unexpectedly slow.
RLIMIT :: 10_000_000
TIMEOUT_MS :: 30_000

SOLVER_OPTIONS :: `(set-option :error-behavior immediate-exit)
(set-option :rlimit %d)
(set-option :timeout %d)
`

// Runs `z3` from `PATH`. Prints why when it fails.
start_solver :: proc(rlimit := RLIMIT) -> (s: ^Solver, ok: bool) {
	// Writing to a process which ended should return an error instead of killing us.
	when ODIN_OS != .Windows {
		posix.signal(.SIGPIPE, auto_cast posix.SIG_IGN)
	}

	child_input, input, input_err := os.pipe()
	if input_err != nil {
		fmt.eprintfln("Cannot create a pipe: %v", input_err)
		return nil, false
	}
	defer os.close(child_input)
	output, child_output, output_err := os.pipe()
	if output_err != nil {
		fmt.eprintfln("Cannot create a pipe: %v", output_err)
		os.close(input)
		return nil, false
	}
	defer os.close(child_output)

	process, err := os.process_start(
		{command = {"z3", "-in", "-smt2"}, stdin = child_input, stdout = child_output, stderr = os.stderr},
	)
	if err != nil {
		fmt.eprintfln("Cannot run z3: %v", err)
		os.close(input)
		os.close(output)
		return nil, false
	}

	s = new(Solver)
	s.process, s.input, s.output = process, input, output
	// They must be allocated now, because `prove` is called with another allocator.
	s.query, s.sent = strings.builder_make(), strings.builder_make()
	_, _ = os.write_string(input, fmt.tprintf(SOLVER_OPTIONS, rlimit, TIMEOUT_MS)) // the first query reports a failure
	reset_solver(s)
	return s, true
}

stop_solver :: proc(s: ^Solver) {
	os.close(s.input) // ends the process
	os.close(s.output)
	_, _ = os.process_wait(s.process)
}

// Forgets all terms. Answers depend on previous queries only up to the last reset, so when each procedure starts with
// it, a change of one procedure can't break proofs of the others.
reset_solver :: proc(s: ^Solver) {
	clear(&s.terms)
	clear(&s.term_indices)
	s.symbols, s.defined, s.knows_fields = 0, 0, false
	strings.write_string(&s.query, "(reset)\n")
	add_term(s, {kind = .Constant, sort = .Bool, value = 0})
	add_term(s, {kind = .Constant, sort = .Bool, value = 1})
}

// Doesn't simplify, `make_*` should be used instead.
add_term :: proc(s: ^Solver, info: Term_Info) -> Term {
	if term, found := s.term_indices[info]; found {
		return term
	}
	term := Term(len(s.terms))
	append(&s.terms, info)
	s.term_indices[info] = term
	return term
}

make_symbol :: proc(s: ^Solver, sort: Sort) -> Term {
	s.symbols += 1
	return add_term(s, {kind = .Symbol, sort = sort, value = i128(s.symbols)})
}

// Symbols made from now on are the same as those made since the reset. It's for paths which repeat the same beginning.
rewind_symbols :: proc(s: ^Solver) {
	s.symbols = 0
}

make_integer :: proc(s: ^Solver, value: i128) -> Term {
	return add_term(s, {kind = .Constant, sort = .Int, value = value})
}

make_not :: proc(s: ^Solver, a: Term) -> Term {
	info := s.terms[a]
	assert(info.sort == .Bool)
	#partial switch info.kind {
	case .Constant:
		return FALSE if a == TRUE else TRUE
	case .Not:
		return info.args[0]
	}
	return add_term(s, {kind = .Not, sort = .Bool, args = {a, 0}})
}

make_and :: proc(s: ^Solver, a, b: Term) -> Term {
	assert(s.terms[a].sort == .Bool && s.terms[b].sort == .Bool)
	switch {
	case a == FALSE || b == FALSE || make_not(s, a) == b:
		return FALSE
	case a == TRUE || a == b:
		return b
	case b == TRUE:
		return a
	}
	return add_term(s, {kind = .And, sort = .Bool, args = {min(a, b), max(a, b)}})
}

make_or :: proc(s: ^Solver, a, b: Term) -> Term {
	return make_not(s, make_and(s, make_not(s, a), make_not(s, b)))
}

make_equal :: proc(s: ^Solver, a, b: Term) -> Term {
	a_info, b_info := s.terms[a], s.terms[b]
	assert(a_info.sort == b_info.sort)
	switch {
	case a == b:
		return TRUE
	case a_info.kind == .Constant && b_info.kind == .Constant:
		return FALSE
	case a == TRUE:
		return b
	case b == TRUE:
		return a
	case a == FALSE:
		return make_not(s, b)
	case b == FALSE:
		return make_not(s, a)
	}
	return add_term(s, {kind = .Equal, sort = .Bool, args = {min(a, b), max(a, b)}})
}

make_less :: proc(s: ^Solver, a, b: Term) -> Term {
	a_info, b_info := s.terms[a], s.terms[b]
	assert(a_info.sort == .Int && b_info.sort == .Int)
	switch {
	case a == b:
		return FALSE
	case a_info.kind == .Constant && b_info.kind == .Constant:
		return TRUE if a_info.value < b_info.value else FALSE
	}
	return add_term(s, {kind = .Less, sort = .Bool, args = {a, b}})
}

// Only for results which surely don't overflow in the program, for example an index in bounds plus one.
make_add :: proc(s: ^Solver, a, b: Term) -> Term {
	split :: proc(s: ^Solver, term: Term) -> (base: Term, constant: i128) {
		info := s.terms[term]
		#partial switch info.kind {
		case .Constant:
			return make_integer(s, 0), info.value
		case .Add:
			if second := s.terms[info.args[1]]; second.kind == .Constant {
				return info.args[0], second.value
			}
		}
		return term, 0
	}
	a_base, a_constant := split(s, a)
	b_base, b_constant := split(s, b)
	constant := make_integer(s, a_constant + b_constant)
	base := b_base
	if zero := make_integer(s, 0); b_base == zero {
		base = a_base
	} else if a_base != zero {
		base = add_term(s, {kind = .Add, sort = .Int, args = {min(a_base, b_base), max(a_base, b_base)}})
	}
	switch {
	case s.terms[base].kind == .Constant:
		return constant
	case a_constant + b_constant == 0:
		return base
	}
	return add_term(s, {kind = .Add, sort = .Int, args = {base, constant}})
}

// Likewise.
make_subtract :: proc(s: ^Solver, a, b: Term) -> Term {
	if info := s.terms[b]; info.kind == .Constant {
		return make_add(s, a, make_integer(s, -info.value))
	}
	// `(x + 1) - x` is a constant.
	a_base, b_base := a, b
	constants: [2]i128
	for base, i in ([]^Term{&a_base, &b_base}) {
		if info := s.terms[base^]; info.kind == .Add && s.terms[info.args[1]].kind == .Constant {
			base^, constants[i] = info.args[0], s.terms[info.args[1]].value
		}
	}
	difference := make_integer(s, 0)
	if a_base != b_base {
		difference = add_term(s, {kind = .Subtract, sort = .Int, args = {a_base, b_base}})
	}
	return make_add(s, difference, make_integer(s, constants[0] - constants[1]))
}

// The solver knows only that it's the same when the pointer and the index are the same. The first field really has the same
// address as the structure, so nothing may be assumed about equality of pointers with different types. The program can't
// compare them.
make_field :: proc(s: ^Solver, pointer: Term, index: int) -> Term {
	assert(s.terms[pointer].sort == .Int)
	return add_term(s, {kind = .Field, sort = .Int, value = i128(index), args = {pointer, 0}})
}

// Decides whether `goal` follows from `assumptions`. The goal `FALSE` asks whether they contradict each other.
prove :: proc(s: ^Solver, assumptions: []Term, goal: Term) -> Answer {
	fail :: proc(s: ^Solver, reason: string) -> Answer {
		fmt.eprintfln("z3 failed: %s", reason)
		s.failed = true
		return .Unknown
	}

	strings.builder_reset(&s.sent)
	if s.failed {
		return .Unknown
	}
	if goal == TRUE {
		return .Proved
	}
	for assumption in assumptions {
		if assumption == FALSE || assumption == goal {
			return .Proved
		}
	}

	negated_goal := make_not(s, goal)
	for info, i in s.terms[s.defined:] {
		term := s.defined + i
		if info.kind == .Symbol {
			fmt.sbprintfln(&s.query, "(declare-const t%d %v)", term, info.sort)
			continue
		}
		if info.kind == .Field && !s.knows_fields {
			strings.write_string(&s.query, "(declare-fun field (Int Int) Int)\n")
			s.knows_fields = true
		}
		fmt.sbprintf(&s.query, "(define-fun t%d () %v ", term, info.sort)
		a, b := int(info.args[0]), int(info.args[1])
		switch info.kind {
		case .Symbol:
			unreachable()
		case .Constant:
			switch {
			case info.sort == .Bool:
				fmt.sbprint(&s.query, info.value == 1)
			case info.value < 0:
				fmt.sbprintf(&s.query, "(- %d)", u128(-info.value))
			case:
				fmt.sbprint(&s.query, info.value)
			}
		case .Not:
			fmt.sbprintf(&s.query, "(not t%d)", a)
		case .And:
			fmt.sbprintf(&s.query, "(and t%d t%d)", a, b)
		case .Equal:
			fmt.sbprintf(&s.query, "(= t%d t%d)", a, b)
		case .Less:
			fmt.sbprintf(&s.query, "(< t%d t%d)", a, b)
		case .Add:
			fmt.sbprintf(&s.query, "(+ t%d t%d)", a, b)
		case .Subtract:
			fmt.sbprintf(&s.query, "(- t%d t%d)", a, b)
		case .Field:
			fmt.sbprintf(&s.query, "(field t%d %d)", a, info.value)
		}
		strings.write_string(&s.query, ")\n")
	}
	s.defined = len(s.terms)

	strings.write_string(&s.query, "(push)\n")
	for assumption in assumptions {
		assert(s.terms[assumption].sort == .Bool)
		fmt.sbprintfln(&s.query, "(assert t%d)", int(assumption))
	}
	fmt.sbprintfln(&s.query, "(assert t%d)\n(check-sat)\n(pop)", int(negated_goal))
	_, write_err := os.write(s.input, s.query.buf[:])
	s.query, s.sent = s.sent, s.query

	// Read even after a failed write, there can be an explanation.
	buffer: [512]u8
	length := 0
	for length < len(buffer) && (length == 0 || buffer[length - 1] != '\n') {
		n, read_err := os.read(s.output, buffer[length:])
		length += n
		if read_err != nil || n == 0 {
			break
		}
	}
	line := strings.trim_space(string(buffer[:length]))
	switch line {
	case "unsat":
		return .Proved
	case "sat":
		return .Refuted
	case "unknown":
		return .Unknown
	case "":
		return fail(s, fmt.tprint(write_err) if write_err != nil else "it ended unexpectedly")
	}
	return fail(s, line)
}
