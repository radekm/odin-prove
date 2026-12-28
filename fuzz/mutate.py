#!/usr/bin/env python3
"""
Breaks rules of the verifier one by one and checks that `fuzz.py` or the tests notice it.

Usage: fuzz/mutate.py [name of a mutation...]
"""
import subprocess,shutil,os,sys
B=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# name: (file, original, broken)
M={
'numbers':('heap','		contents = forget_numbers(v, contents, contents_type)\n','		_ = forget_numbers\n'),
'iterslice':('verify','		if changes_memory if entity < 0 else slice.contains(assigned, entity) {','		if false && changes_memory && entity < 0 && slice.contains(assigned, entity) {'),
'storelive':('verify','		if block.kind == .Shared && block.allocator == v.live {\n			if !is_plain(v.p, v.procedure.types[place.expr]) {','		if block.kind == .Shared && block.allocator == v.live {\n			if false {'),
'nocheck':('verify','			check_live(v, &visited, live.value, live.type, arg.pos, purpose) or_return','			_ = check_live'),
'keeps':('heap','			search(p, visited, known, param, inner[:], field.type) or_return','			_ = search(p, visited, known, param, inner[:], field.type)'),
'sharedany':('heap','chunk.allocator == allocator || chunk.allocator == v.static\n','chunk.allocator == allocator || chunk.allocator == v.static || chunk.allocator == v.live\n'),
'liveowned':('heap','		if !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only','		if allocator != v.live && !proves(v, make_equal(v.solver, block.allocator, allocator)) {\n			fail(v, pos, "%s, but `%s` isn\'t proved, only'),
'liveshared':('heap','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator) >= 0 {\n			return true\n		}\n		index','		if proves_no_memory(v, value) || find_shared(v, pointer, allocator if allocator != v.live else OPAQUE) >= 0 {\n			return true\n		}\n		index'),
'loopelem':('verify','	if !proves(v, is_null(v, pointer)) { // otherwise','	if shared := find_shared(v, pointer); shared < 0 {\n		add_shared(v, element, definition[2:], v.static, slice_expr.pos)\n	} else if !proves(v, is_null(v, pointer)) { // otherwise'),
'block1':('heap','		return check_live(v, visited, contents, contents_type, pos, purpose)\n','		return true\n'),
'literal':('verify','					check_live(v, &visited, element, definition[2:], literal.elems[i].pos, purpose) or_return','					_, _ = element, i'),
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
    o=sh('fuzz/run.sh 400 403').stdout
    found=sum('BUG' in l for l in o.splitlines())
    print(f'{name}: tests {"failed" if t.returncode else "passed"}, bugs with {found} of 4 seeds',flush=True)
    shutil.rmtree(D)
