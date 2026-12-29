#!/usr/bin/env python3
"""
Breaks rules of the verifier one by one and checks that `fuzz.py` or the tests notice it.

Usage: fuzz/mutate.py [name of a mutation...]
"""
import subprocess,shutil,os,sys
B=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# name: (file, original, broken), names starting with `loan` and `walk` use the modes `borrowed` and `walking`
M={
'numbers':('heap','		contents = forget_numbers(v, contents, contents_type)\n','		_ = forget_numbers\n'),
'iterslice':('verify','		if changes_memory if entity < 0 else slice.contains(assigned, entity) {','		if false && changes_memory && entity < 0 && slice.contains(assigned, entity) {'),
'storelive':('verify','			if !is_plain(v.p, v.procedure.types[place.expr]) {\n				is_loan','			if find_loan(v, block.allocator) < 0 {\n				return true\n			}\n			if !is_plain(v.p, v.procedure.types[place.expr]) {\n				is_loan'),
'nocheck':('verify','			check_live(v, &visited, value, place.type, arg.pos, purpose) or_return','			_, _ = check_live, value'),
'keeps':('heap','			search(p, visited, known, param, inner[:], field.type) or_return','			_ = search(p, visited, known, param, inner[:], field.type)'),
'sharedany':('heap','	if inner == outer || inner == v.static {','	if inner == outer || inner == v.static || inner == v.live {'),
'liveowned':('heap','		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only','		if allocator != v.live && !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only'),
'liveshared':('heap','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {\n			return true\n		}\n		index','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator if allocator != v.live else OPAQUE) >= 0 {\n			return true\n		}\n		index'),
'loopelem':('verify','	if !proves(v, is_null(v, pointer)) { // otherwise','	if shared := find_shared(v, pointer); shared < 0 {\n		add_shared(v, element, definition[2:], v.static, slice_expr.pos)\n	} else if !proves(v, is_null(v, pointer)) { // otherwise'),
'block1':('heap','		return check_live(v, visited, contents, contents_type, pos, purpose)\n','		return true\n'),
'literal':('verify','					check_live(v, &visited, element, definition[2:], literal.elems[j].pos, purpose) or_return','					_, _ = element, j'),
'loanlose':('heap','	end_loans(v, chunk, reason) // first, because messages prefer what was lost last\n',''),
'loanpointer':('verify','			end_loans(v, block^, fmt','			_ = (fmt'),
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
}
for name in sys.argv[1:] or M:
    f,a,b=M[name]
    D=f'{B}/build/mutations/{name}'; shutil.rmtree(D,ignore_errors=True)
    shutil.copytree(B,D,ignore=shutil.ignore_patterns('.git','build'))
    p=f'{D}/src/{f}.odin'; s=open(p).read(); assert s.count(a)==1,f'{name} must be updated, the code has changed'
    open(p,'w').write(s.replace(a,b))
    sh=lambda c: subprocess.run(c,shell=True,cwd=D,capture_output=True,text=True)
    os.makedirs(D+'/build')
    c=sh('odin build src -o:speed -out:build/odin-prove')
    if c.returncode: print(name,c.stderr[:500]); continue
    t=sh('odin test src -out:build/test -define:ODIN_TEST_THREADS=1')
    o=sh('fuzz/run.sh 400 403 --mode '+{'loan':'borrowed','walk':'walking'}.get(name[:4],'tiny')).stdout
    found=sum('BUG' in l for l in o.splitlines())
    print(f'{name}: tests {"failed" if t.returncode else "passed"}, bugs with {found} of 4 seeds',flush=True)
    shutil.rmtree(D)
