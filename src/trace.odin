package odin_prove

import "core:fmt"
import "core:io"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

// Tracing must change neither results nor queries, so nothing here calls `make_*`, `proves` or `decide`.

// Writers are called with an allocator whose memory is freed after each path.
Trace_Options :: struct {
	procedure: string, // all procedures when it's empty
	output:    io.Writer, // for the course of proofs
	queries:   io.Writer, // for queries which are sent to Z3, with comments
}

Name :: struct {
	text:       string,
	is_pointer: bool, // or an allocator
}

// Paths repeat what the previous ones have already printed.
is_tracing :: proc(v: ^Verifier) -> bool {
	return v.is_output_traced && v.step >= len(v.steps)
}

trace :: proc(v: ^Verifier, format: string, args: ..any, is_heading := false) {
	if !is_tracing(v) {
		return
	}
	indentation := strings.repeat("\t", 0 if is_heading else v.nesting + 1)
	text := fmt.aprintf(format, ..args)
	text, _ = strings.replace_all(text, "\n", strings.concatenate({"\n", indentation}))
	fmt.wprintfln(v.p.trace.output, "%s%s", indentation, text)
}

trace_chunk :: proc(v: ^Verifier, sign: string, chunk: Chunk, reason := "") {
	if !is_tracing(v) {
		return
	}
	v.names = name_terms(v)
	text := describe_chunk(v, chunk)
	v.names = nil
	if text == "" { // known elements of a fixed array own nothing
		return
	}
	trace(v, "%s %s%s%s", sign, text, ": " if reason != "" else "", reason)
}

// The first line of the code.
code_at :: proc(v: ^Verifier, pos: tokenizer.Pos) -> string {
	line := source_text(v.p, v.procedure.file, pos.offset, len(v.procedure.file.src))
	if end := strings.index_byte(line, '\n'); end >= 0 {
		line = line[:end]
	}
	return fmt.aprintf("%s %s", position_text(v.p, pos), strings.trim_space(line))
}

// Prints everything known at this place.
trace_state :: proc(v: ^Verifier) {
	if !is_tracing(v) {
		return
	}
	reach_text :: proc(v: ^Verifier, reach: Reach) -> string {
		texts: [dynamic]string
		for chunks in ([][]Chunk{v.chunks[:], v.hidden[:]}) {
			for chunk in chunks {
				if slice.contains(reach.chunks, chunk.id) {
					append(&texts, describe_chunk(v, chunk))
				}
			}
		}
		for allocator in reach.allocators {
			append(&texts, describe_term(v, allocator))
		}
		return strings.join(texts[:], " or ")
	}

	values, owned, hidden, shared, borrowed, facts: [dynamic]string
	v.names = name_terms(v, &values)
	defer v.names = nil
	for chunk in v.chunks {
		if text := describe_chunk(v, chunk); text != "" {
			append(&owned, text)
		}
	}
	for chunk in v.hidden {
		if text := describe_chunk(v, chunk); text != "" {
			append(&hidden, text)
		}
	}
	for chunk in v.shared {
		if index := find_loan(v, chunk.allocator); index >= 0 {
			text := fmt.aprintf("%s from %s", describe_term(v, chunk.pointer), reach_text(v, v.loans[index].reach))
			append(&borrowed, text)
		} else if chunk.pointer != v.static { // all literals are there
			append(&shared, describe_chunk(v, chunk))
		}
	}
	for fact, i in v.facts {
		if !slice.contains(v.facts[:i], fact) {
			append(&facts, term_text(v, fact))
		}
	}
	changed: [dynamic]string
	for value, i in v.contexts {
		if value.term != v.params[len(v.params) - len(v.contexts) + i].term {
			append(&changed, fmt.aprintf("%s = %s", CONTEXT_PARAMS[i], describe_term(v, value.term)))
		}
	}
	if len(owned) == 0 {
		append(&owned, "nothing")
	}
	trace(v, "owned: %s", strings.join(owned[:], ", "))
	for group in ([]struct {
			name:  string,
			texts: []string,
		} {
			{"owned outside of the loop", hidden[:]},
			{"shared", shared[:]},
			{"borrowed", borrowed[:]},
			{"values", values[:]},
			{"changed", changed[:]},
			{"facts", facts[:]},
		}) {
		if len(group.texts) > 0 {
			trace(v, "%s: %s", group.name, strings.join(group.texts, ", "))
		}
	}
}

// Names under which the program knows terms now. `values` get everything which has the same value as something else.
name_terms :: proc(v: ^Verifier, values: ^[dynamic]string = nil) -> map[Term]Name {
	add_name :: proc(v: ^Verifier, names: ^map[Term]Name, term: Term, name: Name, values: ^[dynamic]string) {
		if term == OPAQUE {
			return
		}
		is_constant := v.solver.terms[term].kind == .Constant
		if !is_constant && term not_in names {
			names[term] = name
		} else if values != nil {
			v.names = names^
			append(values, fmt.aprintf("%s = %s", name.text, term_text(v, term, name.is_pointer)))
		}
	}
	add_names :: proc(
		v: ^Verifier, names: ^map[Term]Name, value: Value, type, text: string, values: ^[dynamic]string,
	) {
		#partial switch _, kind := resolve_type(v.p, type); kind {
		case .Struct:
			for field, i in struct_fields(v.p, type) {
				if i < len(value.fields) {
					add_names(v, names, value.fields[i], field.type, strings.concatenate({text, ".", field.name}), values)
				}
			}
		case .Array:
			for element in value.fields {
				add_names(v, names, element, element_type(v.p, type), strings.concatenate({text, "[_]"}), nil)
			}
		case .String, .Slice:
			if len(value.fields) == 2 {
				add_name(v, names, value.fields[0].term, {text, true}, values)
				add_name(v, names, value.fields[1].term, {fmt.aprintf("len(%s)", text), false}, values)
			}
		case .Dynamic:
			if len(value.fields) == DYNAMIC_FIELDS {
				add_name(v, names, value.fields[0].term, {text, true}, values)
				add_name(v, names, value.fields[1].term, {fmt.aprintf("len(%s)", text), false}, values)
				add_name(v, names, value.fields[2].term, {fmt.aprintf("cap(%s)", text), false}, values)
				add_name(v, names, value.fields[3].term, {fmt.aprintf("%s.allocator", text), true}, values)
			}
		case:
			is_number := kind == .Boolean || kind == .Number || kind == .Enum
			add_name(v, names, value.term, {text, !is_number}, values)
		}
	}

	names := make(map[Term]Name)
	names[v.static] = {"static", true}
	names[v.live] = {"live", true}
	names[v.stack] = {"stack", true}
	names[v.forever] = {"forever", true}
	for param, i in v.procedure.params {
		if is_context(param) && i < len(v.params) {
			names[v.params[i].term] = {param.name, true}
		}
	}
	for global in v.globals {
		names[global.pointer] = {strings.concatenate({"&", v.p.semantics.entities[global.entity].name}), true}
	}
	for place, i in v.places {
		if v.regions[i] not_in names {
			names[v.regions[i]] = {fmt.aprintf("live %s", place.name), true}
		}
	}
	for local in v.locals {
		if local.pointer != OPAQUE && local.entity >= 0 {
			names[local.pointer] = {strings.concatenate({"&", local.name}), true}
		}
	}
	#reverse for local in v.locals {
		add_names(v, &names, local.value, local.type, local.name, values)
	}
	for local in v.locals { // literals which no variable refers to
		if local.pointer != OPAQUE && local.pointer not_in names {
			names[local.pointer] = {strings.concatenate({"&", local.name}), true}
		}
	}

	// Lost blocks are the last, because their contents can be out of date.
	blocks: [dynamic]Chunk
	for chunks in ([][]Chunk{v.chunks[:], v.hidden[:]}) {
		for chunk in chunks {
			if chunk.kind == .Block {
				append(&blocks, chunk)
			}
		}
	}
	owned_count := len(blocks)
	#reverse for lost in v.lost {
		if lost.kind == .Block {
			append(&blocks, lost.chunk)
		}
	}
	named: map[Term]struct{} // pointers to blocks whose contents have names
	named_arrays: map[int]struct{}
	search: for {
		for address in v.addresses {
			if address.field < 0 {
				if address.pointer not_in names {
					names[address.pointer] = {address.text, true}
				}
				continue
			}
			if base, is_known := names[address.base]; is_known && address.pointer not_in names {
				field := struct_fields(v.p, address.struct_type)[address.field].name
				names[address.pointer] = {fmt.aprintf("&%s.%s", strings.trim_prefix(base.text, "&"), field), true}
			}
		}
		for block, i in blocks {
			base, is_known := names[block.pointer]
			if !is_known || block.pointer in named {
				continue
			}
			named[block.pointer] = {}
			_, kind := resolve_type(v.p, block.type)
			text := base.text if kind == .Struct || kind == .Array else strings.concatenate({base.text, "^"})
			if strings.has_prefix(base.text, "&") {
				text = base.text[1:]
			}
			for element in block.elements {
				v.names = names
				element_text := fmt.aprintf("%s[%s]", text, describe_number(v, element.index))
				add_names(v, &names, element.value, element_type(v.p, block.type), element_text, values if i < owned_count else nil)
			}
			add_names(v, &names, block.value, block.type, text, values if i < owned_count else nil)
			continue search
		}
		for chunk in v.chunks {
			if chunk.kind != .Elements || chunk.array in named_arrays {
				continue
			}
			name := describe_array(v, chunk.array)
			if name == "?" {
				continue
			}
			named_arrays[chunk.array] = {}
			for element in chunk.elements {
				v.names = names
				element_text := fmt.aprintf("%s[%s]", name, describe_number(v, element.index))
				v.names = nil
				add_names(v, &names, element.value, element_type(v.p, chunk.type), element_text, values)
			}
			continue search
		}
		break
	}
	for result, i in v.results {
		text := fmt.aprintf("%s()", v.called.name)
		if len(v.results) > 1 {
			name := v.called.results[i].name
			text = fmt.aprintf("%s.%s", text, name if name != "" else fmt.aprint(i))
		}
		add_names(v, &names, result, v.called.results[i].type, text, nil)
	}
	return names
}

// `v.names` must be set. `is_pointer` says how zero is written.
term_text :: proc(v: ^Verifier, term: Term, is_pointer := true) -> string {
	comparison :: proc(v: ^Verifier, a, b: Term, operator: string) -> string {
		a, b := a, b
		is_equality := operator == "==" || operator == "!="
		if is_equality && v.solver.terms[a].kind == .Constant {
			a, b = b, a
		}
		is_pointer := is_equality && (v.names[a].is_pointer || a not_in v.names)
		return fmt.aprintf("%s %s %s", term_text(v, a, false), operator, term_text(v, b, is_pointer))
	}

	info := v.solver.terms[term]
	a, b := info.args[0], info.args[1]
	switch info.kind {
	case .Constant:
		if info.sort == .Bool {
			return "true" if term == TRUE else "false"
		}
		return "nil" if info.value == 0 && is_pointer else fmt.aprint(info.value)
	case .Symbol, .Field:
		return describe_term(v, term)
	case .Not:
		inner := v.solver.terms[a]
		#partial switch inner.kind {
		case .Equal:
			return comparison(v, inner.args[0], inner.args[1], "!=")
		case .Less:
			return comparison(v, inner.args[0], inner.args[1], ">=")
		}
		return fmt.aprintf("not %s", term_text(v, a))
	case .And:
		return fmt.aprintf("(%s and %s)", term_text(v, a), term_text(v, b))
	case .Equal:
		return comparison(v, a, b, "==")
	case .Less:
		return comparison(v, a, b, "<")
	case .Add, .Subtract:
		return describe_number(v, term)
	}
	return ""
}

// Asks the solver whether the goal follows from the facts and writes down the query.
ask :: proc(v: ^Verifier, goal: Term, description := "") -> Answer {
	answer := prove(v.solver, v.facts[:], goal)
	sent := string(v.solver.sent.buf[:])
	if !v.are_queries_traced && !is_tracing(v) {
		return answer
	}
	answer_texts := [Answer]string{.Unknown = "unknown", .Proved = "yes", .Refuted = "no"}
	v.names = name_terms(v)
	defer v.names = nil
	goal_text := "contradiction" if goal == FALSE else description if description != "" else term_text(v, goal)
	trace(v, "prove %s: %s", goal_text, answer_texts[answer])
	if !v.are_queries_traced || sent == "" {
		return answer
	}

	b := strings.builder_make()
	fmt.sbprintfln(&b, "\n; %s: %s", v.procedure.name, code_at(v, v.pos))
	fmt.sbprintfln(&b, "; prove %s: %s", goal_text, answer_texts[answer])
	assertion_count := 0
	for line in strings.split_lines_iterator(&sent) {
		strings.write_string(&b, line)
		if strings.has_prefix(line, "(assert ") {
			is_goal := assertion_count == len(v.facts)
			fmt.sbprintf(&b, " ; %s", "the goal, negated" if is_goal else term_text(v, v.facts[assertion_count]))
			assertion_count += 1
		}
		strings.write_byte(&b, '\n')
	}
	io.write_string(v.p.trace.queries, strings.to_string(b))
	return answer
}
