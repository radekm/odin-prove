#!/usr/bin/env python3
"""
Breaks rules of the verifier one by one and checks that `fuzz.py` or the tests notice it.

Usage: fuzz/mutate.py [-tests] [name of a mutation...]

With `-tests` it runs only the tests, which is much faster.
"""
import subprocess,shutil,os,sys
B=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# name: (file, original, broken), names starting with `loan`, `walk`, `vars`, `field`, `slice`, `array` and `struct` use the
# modes `borrowed`, `walking`, `variables`, `fields`, `slices`, `arrays` and `literals`
M={
'numbers':('heap','		contents = forget_numbers(v, contents, contents_type)\n','		_ = forget_numbers\n'),
'iterslice':('verify','		if is_in_memory && changes_memory || slice.contains(assigned, entity) {','		if false && is_in_memory && changes_memory && slice.contains(assigned, entity) {'),
'storelive':('verify','			if !is_plain(v.p, v.procedure.types[place.expr]) {\n				is_loan','			if find_loan(v, block.allocator) < 0 {\n				return true\n			}\n			if !is_plain(v.p, v.procedure.types[place.expr]) {\n				is_loan'),
'nocheck':('verify','			check_live(v, &visited, value, place.type, arg.pos, purpose) or_return','			_, _ = check_live, value'),
'keeps':('heap','			search(p, visited, known, param, inner[:], field.type) or_return','			_ = search(p, visited, known, param, inner[:], field.type)'),
'sharedany':('heap','	if inner == outer || inner == v.static {','	if inner == outer || inner == v.static || inner == v.live {'),
'liveowned':('heap','		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only','		if allocator != v.live && !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only'),
'liveshared':('heap','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {\n			return true\n		}\n		index','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator if allocator != v.live else OPAQUE) >= 0 {\n			return true\n		}\n		index'),
'loopelem':('verify','		if region, is_known := shared_region(v, values, type); is_known {\n','		if region, is_known := shared_region(v, values, type); true {\n			region = region if is_known else v.static\n'),
'block1':('heap','		return check_live(v, visited, contents, contents_type, pos, purpose)\n','		return true\n'),
'literal':('verify','					check_live(v, &visited, element, definition[2:], literal.elems[j].pos, purpose) or_return','					_, _ = element, j'),
'loanlose':('heap','	end_loans(v, chunk, reason) // first, because messages prefer what was lost last\n',''),
'loanpointer':('verify','			end_loans(v, block^, fmt.aprintf("`%s` was','			_ = (fmt.aprintf("`%s` was'),
'loanunfold':('heap','		unfolded = join_reach(unfolded, {chunks = {added.id}})\n',''),
'loanunfoldin':('heap','		unfolded = join_reach(unfolded, reach_of(v, added.allocator))\n',''),
'loanreset':('heap','			if ok, full_reason := is_live(v, allocator, reason); !ok {\n				end_loan','			if ok, full_reason := is_live(v, allocator, reason); !ok && len(v.loans) == 0 {\n				end_loan'),
'loanresetowned':('heap','			if chunk.kind != .Shared {\n				end_loans','			if false {\n				end_loans'),
'loannumbers':('verify','			forget_borrowed_numbers(v, reach_of(v, block.allocator))\n',''),
'loannumberscall':('heap','		forget_borrowed_numbers(v, reach)\n',''),
'loannumbersloop':('verify','		forget_borrowed_numbers(v, loan.reach) // other','		_ = loan // other'),
'loanblock':('heap','		add_owned_reach(v, visited, v.chunks[index])\n',''),
'loanpredicate':('heap','					add_owned_reach(v, visited, chunk)\n',''),
'loanshared':('heap','		loan.reach = join_reach(loan.reach, reach)\n','		_, _ = loan, reach\n'),
'loanstore':('verify','				is_loan := find_loan(v, block.allocator) >= 0\n','				is_loan := find_loan(v, block.allocator) >= 0\n				if is_loan {\n					return true\n				}\n'),
'loansource':('heap','			if allocator == other || is_param && other == v.live {','			if allocator == other || is_param {'),
'loanpart':('heap','		if !slice.contains(outer_reach.chunks, id) {\n			return false','		if false {\n			return false'),
'loanfrom':('heap','		if !has_source || is_place_in(place, assertion.values[1]) {\n			reach','		if has_source && !is_place_in(place, assertion.values[1]) || !has_source && i == 0 {\n			reach'),
'walksource':('heap','	if source.is_loan && find_loan(v, source.region) < 0 {','	if false && source.is_loan {'),
'walkpart':('heap','			if !is_part_of(v, region_of(v, reach), wanted.allocator) {','			if false && len(reach.chunks) > 0 {'),
'walkreach':('heap','	region := region_of(v, reach)\n	add_shared','	region := region_of(v, {allocators = reach.allocators})\n	add_shared'),
'walkallocators':('heap','	region := region_of(v, reach)\n	add_shared','	region := region_of(v, {chunks = reach.chunks})\n	add_shared'),
'walkpath':('heap','	return a.root == b.root && a.index == b.index &&','	return a.root == b.root &&'),
'walkshared':('heap','find_shared(v, wanted.pointer, wanted.allocator) < 0 {','find_shared(v, wanted.pointer) < 0 {'),
'varsend':('verify','		lose_chunk(v, index, fmt.aprintf("`%s` ended", entity.name))\n',''),
'varslost':('verify','		if index < 0 {\n			fail(v, v.pos, "`%s` ends','		if index < 0 {\n			continue\n		}\n		if index < 0 {\n			fail(v, v.pos, "`%s` ends'),
'varsreturn':('verify','	v.pos = pos\n	end_locals(v, visible) or_return\n','	v.pos = pos\n	if flow.kind == .Next {\n		end_locals(v, visible) or_return\n	}\n'),
'varsunnamed':('heap','				append(&v.origins, Origin{block.pointer, block.allocator})\n','				append(&v.origins, Origin{block.pointer, v.params[len(v.params) - 1].term})\n'),
'varsstack':('heap','				if is_in_memory && proves(','				if is_in_memory || proves('),
'varsreset':('heap','				if owns_unnamed(chunk.predicate) {','				if false && owns_unnamed(chunk.predicate) {'),
'varsoriginreset':('heap','		if ok, _ := is_live(v, v.origins[i].allocator, reason); ok {','		if ok, _ := is_live(v, v.origins[i].allocator, reason); ok || true {'),
'varsorigin':('heap','					unordered_remove(&v.origins, i)\n					break\n','					_ = i\n					break\n'),
'varsoriginloop':('verify','	clear(&v.origins) // they','	_ = 0 // they'),
'varschanged':('verify','				is_same := proves_same_pointers(v, unchanged.value, block.value, block.type, block.split)\n','				is_same := true\n'),
'varschangedend':('verify','			end_loans(v, block^, fmt.aprintf("`%s` may be changed','			_ = (fmt.aprintf("`%s` may be changed'),
'varscond':('verify','	if cond != nil {\n		ast.walk(','	if false {\n		ast.walk('),
'varskept':('verify','				if !is_kept {\n','				if false && !is_kept {\n'),
'varsnumbers':('verify','		block.value = forget_numbers(v, block.value, type)\n		append','		append'),
'varsresult':('verify','					v.chunks[index].value = value\n','					_ = value\n'),
'varsresultlocal':('verify','				} else if local.pointer == OPAQUE {\n					local.value = value\n','				} else if local.pointer == OPAQUE {\n					_ = local\n'),
'varsglobalstore':('heap','	if inner == outer || inner == v.static {','	if inner == outer || inner == v.static || outer == v.forever && is_region(v, inner) {'),
'varsglobalowned':('heap','		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only','		if allocator != v.forever && !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only'),
'varsglobalin':('heap','	if inner == outer || inner == v.static {','	if inner == outer || inner == v.static || inner == v.forever {'),
'varsglobalstatic':('heap','		if kind == .String && allocator == v.forever {','		if allocator == v.forever {'),
'varsglobalslice':('verify','entity in v.p.changed_globals || slice','slice'),
'varsglobalfield':('bind','		case ^ast.Selector_Expr:\n			if !is_indirect(f, e.expr) {','		case ^ast.Selector_Expr:\n			if false {'),
'varsglobaladdress':('bind','					if n.op.kind == .And {\n						add_place','					if false {\n						add_place'),
'varsslice':('verify',' || slice.contains(v.procedure.pointed[:], entity)\n		if is_in_memory','\n		if is_in_memory'),
'varsdeferorder':('verify','	#reverse for stmt in deferred {','	for stmt in deferred {'),
'varsdeferreturn':('verify','		exec_stmt(v, stmt) or_return // it','		if flow.kind == .Return {\n			break\n		}\n		exec_stmt(v, stmt) or_return // it'),
'varsdeferjump':('verify','		exec_stmt(v, stmt) or_return // it','		if flow.kind != .Return && flow.kind != .Next {\n			break\n		}\n		exec_stmt(v, stmt) or_return // it'),
'varsfallthrough':('verify','			if flow.kind != .Fallthrough {\n				break\n			}\n','			if true {\n				break\n			}\n'),
'varsrangeend':('verify','.Lt_Eq if includes_high else .Lt, tag','.Lt_Eq, tag'),
'varsrangefull':('verify','.Lt_Eq if includes_high else .Lt, tag','.Lt, tag'),
'varsdefault':('verify','				default = i //','				selected = i\n				break search //'),
'varsenum':('verify','	case .Number, .Enum:\n		if number, ok := strconv','	case .Enum:\n		return {term = make_integer(v.solver, 0)}\n	case .Number:\n		if number, ok := strconv'),
'fieldfree':('verify','		if v.chunks[index].is_field || !proves(','		if !proves('),
'fieldfrom':('heap','} else if block.is_field || !proves(','} else if !proves('),
'fieldrestored':('heap','block.is_field = chunk.allocator, chunk.is_unnamed, true','block.is_field = chunk.allocator, chunk.is_unnamed, false'),
'fieldjoin':('heap','			if part_index < 0 {\n				return -1\n','			if part_index < 0 {\n				return index\n'),
'fieldjoinvalue':('heap','				block.value.fields[address.field] = part.value\n','				block.value.fields[address.field] = make_value(v, address.type, is_zero = true)\n'),
'fieldtwice':('heap','			if index < 0 || slice.contains(v.chunks[index].split, address.field) {','			if index < 0 {'),
'fieldloantake':('heap','					loan.reach = join_reach(loan.reach, {chunks = {v.last_id}})\n','					_ = loan\n'),
'fieldloanjoin':('heap','				loan.reach = join_reach(loan.reach, {chunks = {id}})\n',''),
'fieldmove':('heap','				return check_shared(v, {term = address.base}, base_type, allocator, pos, base_purpose)\n','				_, _ = base_type, base_purpose\n				return true\n'),
'fieldlost':('verify','		for index >= 0 && len(fields) > 0 && slice','		for false && slice'),
'fieldwhole':('verify','		if index >= 0 && len(fields) == 0 {\n			index = join','		if false {\n			index = join'),
'fieldshared':('heap','find_shared(v, address.base, allocator); base','find_shared(v, address.base); base'),
'fieldkept':('verify','						is_kept &&= slice.contains(variable.split, field)\n','						_ = field\n'),
'fieldchanged':('verify','block.type, block.split)','block.type, {0, 1, 2, 3} if len(block.split) > 0 else nil)'),
'fieldread':('heap','		if !is_found {\n			fail(v, v.pos, "`%s` can\'t be read, because its','		if false {\n			fail(v, v.pos, "`%s` can\'t be read, because its'),
'slicesame':('verify','	part.fields[0].term = add_part(','	part.fields[0].term = pointer if starts_at_zero else add_part('),
'slicedelete':('verify','	index := find_block(v, pointer, memory_type(v.p, v.procedure.types[call.args[0]]))\n','	index, _ := find_owned_array(v, pointer, memory_type(v.p, v.procedure.types[call.args[0]]))\n'),
'sliceempty':('verify','		if decide(v, is_null(v, pointer)) {\n			break','		if decide(v, is_empty(v, args[0])) {\n			break'),
'sliceown':('heap','		index := find_block(v, wanted.pointer, wanted.type)\n','		index, _ := find_owned_array(v, wanted.pointer, wanted.type)\n'),
'slicepartempty':('verify','		assume(v, make_equal(s, is_empty(v, part), make_equal(s, low, high)))\n','		assume(v, is_empty(v, part))\n'),
'slicehigh':('verify','			part.fields[1].term = high\n','			part.fields[1].term = make_integer(s, 0)\n'),
'slicemoved':('heap','				return check_shared(v, base, base_type, allocator, pos, base_purpose)\n','				_, _, _ = base, base_type, base_purpose\n				return true\n'),
'slicelivepart':('heap','					check_live(v, visited, contents, memory_type(v.p, type), pos, purpose) or_return\n','					_ = contents\n'),
'slicestored':('verify','	if is_static(v, element, type) {\n','	if is_static(v, element, type) || true {\n'),
'sliceloan':('verify','		if !is_plain(v.p, v.procedure.types[place.expr]) {\n			end_loans','		if !is_elements(block.type) && !is_plain(v.p, v.procedure.types[place.expr]) {\n			end_loans'),
'sliceread':('heap','			return index >= 0\n		case .Unknown:','			return true\n		case .Unknown:'),
'slicemake':('verify','		if decide(v, is_null(v, pointer)) {\n			results[0] = make_value(','		if proves(v, is_null(v, pointer)) {\n			results[0] = make_value('),
'slicenilsize':('heap',' && has_size(v.p, memory) {',' {'),
'slicetruncated':('verify',' && definition != "i128" && definition != "u128"\n','\n	_ = definition\n'),
'sliceoutside':('verify','	add_checkpoint(v, expr, can_pass)\n	assume','	add_checkpoint(v, expr, true)\n	assume'),
'slicecompare':('verify','	if kind != .String || proves_no_memory(v, left)','	if true || kind != .String || proves_no_memory(v, left)'),
'sliceswitch':('verify','				check_compared_strings(v, tag, value, s.cond, expr) or_return\n',''),
'sliceswitchlow':('verify','					check_compared_strings(v, tag, low_value, s.cond, low) or_return\n',''),
'sliceswitchhigh':('verify','					check_compared_strings(v, tag, high_value, s.cond, high) or_return\n',''),
'sliceloopsize':('verify','	if !is_elements(type) || has_size(v.p, type) {\n','	if true {\n'),
'arrayunknown':('heap','		if element := element_type(v.p, type); !is_zero && !is_plain(v.p, element) {','		if element := element_type(v.p, type); false && !is_plain(v.p, element) {'),
'arraymoved':('heap','			check_shared(v, element, element_type(v.p, type), allocator, pos, purpose) or_return\n','			_ = element\n'),
'arraylive':('heap','			check_live(v, visited, element, element_type(v.p, type), pos, purpose) or_return\n','			_ = element\n'),
'arraykeeps':('heap','		case .Array:\n			return is_plain(p, type)\n','		case .Array:\n			return true\n'),
'arraysame':('heap','				if proves_same_pointers(v, other, element, element_type(v.p, type)) {','				if other.term == other.term {'),
'arraysamezero':('heap','			return false\n		}\n		return a.term == ARRAY && b.term == ARRAY\n','			return len(a.fields) == 0\n		}\n		return a.term == ARRAY && b.term == ARRAY\n'),
'arraystatic':('verify','			return data_pointer(value) == v.static || data','			return kind == .String || data'),
'arrayinplace':('verify','		} else if is_variable || is_in_memory(v, expr) {','		} else if false && is_variable {'),
'arrayvariable':('verify','			is_variable = kind == .Parameter || kind == .Variable\n','			is_variable = kind == .Parameter\n'),
'arraylast':('verify','		if includes_high && !is_simple && decide(','		if false && !is_simple && decide('),
'arrayrangeend':('verify','.Lt_Eq if includes_high else .Lt, number','.Lt, number'),
'arraylow':('verify','		above := compare(v, .Gt_Eq, number, low_value','		above := compare(v, .Gt, number, low_value'),
'arrayreference':('verify','			return entity if !slice.contains(v.procedure.references[:], entity) else -1\n','			return entity\n'),
'arrayroot':('verify','		case ^ast.Index_Expr:\n			if _, kind := resolve_type(v.p, v.procedure.types[e.expr]); kind != .Array {','		case ^ast.Index_Expr:\n			if _, kind := resolve_type(v.p, v.procedure.types[e.expr]); true || kind != .Array {'),
'arrayread':('verify','	if is_element && !is_plain(v.p, type) {\n','	if is_element && !is_plain(v.p, type) && len(values) > 0 {\n		return values[len(values) - 1]\n	}\n	if is_element && !is_plain(v.p, type) {\n'),
'arrayfree':('heap',"			if address.field < 0 { // arrays can't be split\n				is_in_array = true\n				continue\n			}\n","			if address.field < 0 { // arrays can't be split\n				is_in_array = true\n				return find_block(v, address.base, address.struct_type, can_split)\n			}\n"),
'arrayoutside':('verify','			check_index(v, e, make_integer(v.solver, array_length(array))) or_return\n			place.fields','			check_index(v, e, make_integer(v.solver, array_length(array) + 9)) or_return\n			place.fields'),
'arraysizes':('types','		return a_definition[:a_end] == b_definition[:b_end] &&\n','		return b_end > 0 &&\n'),
'structfield':('verify','				value.fields[index] = part //','				_ = part //'),
'structname':('bind','		if field.name != ident.name {\n','		if i != order {\n'),
'structposition':('bind','		return order, fields[order].type, value, true','		return len(fields) - 1 - order, fields[order].type, value, true'),
'structorder':('verify','		for elem, i in e.elems { //','		#reverse for elem, i in e.elems { //'),
'structlarge':('verify','		value = make_value(v, type, is_zero = true)\n		for elem, i in e.elems','		value = make_value(v, type, is_zero = true)\n		for &field in value.fields {\n			field.term = make_integer(s, 0) if field.term == OPAQUE && len(field.fields) == 0 else field.term\n		}\n		for elem, i in e.elems'),
'structargument':('bind','	return literal if is_literal && literal.type == nil && kind == .Slice else nil','	return literal if is_literal && kind != .Unknown else nil'),
}
only_tests='-tests' in sys.argv
for name in [a for a in sys.argv[1:] if a!='-tests'] or M:
    f,a,b=M[name]
    D=f'{B}/build/mutations/{name}'; shutil.rmtree(D,ignore_errors=True)
    shutil.copytree(B,D,ignore=shutil.ignore_patterns('.git','build'))
    p=f'{D}/src/{f}.odin'; s=open(p).read(); assert s.count(a)==1,f'{name} must be updated, the code has changed'
    open(p,'w').write(s.replace(a,b))
    sh=lambda c: subprocess.run(c,shell=True,cwd=D,capture_output=True,text=True)
    os.makedirs(D+'/build')
    c=sh('odin build src '+('-o:none' if only_tests else '-o:speed')+' -out:build/odin-prove')
    if c.returncode: print(name,c.stderr[:500]); continue
    t=sh('odin test src -out:build/test -define:ODIN_TEST_THREADS=1')
    if only_tests: print(f'{name}: tests {"failed" if t.returncode else "passed"}',flush=True); shutil.rmtree(D); continue
    o=sh('fuzz/run.sh 400 403 --mode '+{'loan':'borrowed','walk':'walking','vars':'variables','fiel':'fields','slic':'slices','arra':'arrays','stru':'literals'}.get(name[:4],'tiny')).stdout
    found=sum('BUG' in l for l in o.splitlines())
    print(f'{name}: tests {"failed" if t.returncode else "passed"}, bugs with {found} of 4 seeds',flush=True)
    shutil.rmtree(D)
