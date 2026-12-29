#!/usr/bin/env python3
"""
Generates random procedures with contracts, verifies them and runs those which were accepted. The allocator puts each
block to its own page and protects it after it's freed, so a crash or a wrong free is a bug in the verifier.

It runs in rounds, each one can call only procedures accepted in the previous ones. Everything is in `fuzz/` next to
the prover and it's kept only when a bug is found.

Modes:
  general  all statements and assertions
  focused  live parameters and predicates, slow
  tiny     short procedures which read, create, pass and walk through memory, it finds most bugs
  borrowed like `tiny`, but procedures return pointers from live parameters and callers use them
  walking  like `tiny`, but callers often walk through owned memory and use the pointers after the loop
  variables  addresses of local and global variables, `owns` without `from`, `defer` and `switch`, when it runs, local
           variables are in their own pages, which are protected at the end of their block
  fields   like `variables`, but it also uses addresses of fields
  slices   `make`, `delete`, elements of slices, their addresses, parts of slices and strings
"""
import argparse,random,sys,os,subprocess,re,shutil
ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('seed',type=int)
ap.add_argument('--mode',choices=['general','focused','tiny','borrowed','walking','variables','fields','slices'],default='tiny')
ap.add_argument('--prover',default=os.path.dirname(os.path.abspath(__file__))+'/../build/odin-prove')
ap.add_argument('--stats',action='store_true',help='print the most frequent reasons of refusal')
ap.add_argument('--build-flags',default='',help='for `odin build` of accepted procedures')
opt=ap.parse_args()
seed=opt.seed; mode=opt.mode; prover=os.path.abspath(opt.prover)
NP,ROUNDS,TIMEOUT={'general':(25,8,8),'focused':(12,20,12),'tiny':(25,16,12),'borrowed':(25,16,12),'walking':(25,16,12),'variables':(25,16,12),'fields':(25,16,12),'slices':(25,16,12)}[mode] # procedures in a round
R=random.Random(seed); W=f'{os.path.dirname(prover)}/fuzz/{mode}_{seed}'
shutil.rmtree(W,ignore_errors=True); os.makedirs(W+'/v'); os.makedirs(W+'/r')
HEAD='''package fz
import "base:runtime"
import "core:strings"
Allocator :: runtime.Allocator
Node :: struct { next: ^Node, other: ^Node, name: string, names: []string, value: int }
Pair :: struct { n: ^Node, s: string, x: []string, value: int }
make_names :: proc(a: Allocator) -> []string {
	xs, _ := make([]string, 3, a)
	if len(xs) == 3 { xs[0], _ = strings.clone("p", a); xs[1] = "lit"; xs[2], _ = strings.clone("r", a) }
	return xs
}
make_one :: proc(a: Allocator) -> []string {
	xs, _ := make([]string, 1, a)
	if len(xs) == 1 { xs[0] = "one" }
	return xs
}
'''
if mode in ('variables','fields'): HEAD+='g0, g1: Node\ngp: ^Node\n'
if mode=='fields': HEAD+='Big :: struct { n0: Node, value: int, n1: Node, link: ^Node }\ngb: Big\n'
def ch(*xs): return R.choice(xs)
def clause(f,t,name):
    c=R.random()
    e={'N':'nil','S':'""','X':'nil'}[t]
    if c<(.12 if mode=='general' else .06 if mode=='walking' else .35): return None
    if c<.4: return f'n.{f} == {e}'
    if c<.55: return f'n.{f} in a'
    if t=='N' and c<.85 and (mode!='tiny' or f=='next'): return f'{name}(n.{f}, a)'
    if t!='N' and c<.85: return f'(n.{f} == {e} or owns n.{f} from a)' if t=='S' else f'n.{f} == {e}'
    return f'(n.{f} == {e} or owns n.{f} from a)' if t!='X' else f'n.{f} in a'
preds=[]
for i in range(4):
    nm=f'q{i}'
    cs=[clause(f,t,nm) for f,t in (('next','N'),('other','N'),('name','S'),('names','X'))]
    preds.append(f'predicate {nm}(n: ^Node, a: Allocator):\n    n == nil or ({" and ".join(["owns n from a"]+[c for c in cs if c])})\n')
if mode in ('variables','fields'):
    preds.append('predicate u0(n: ^Node, a: Allocator):\n    owns n and n.next in a\n')
    preds.append('predicate u1(n: ^Node, a: Allocator):\n    owns n and q0(n.next, a)\n')
    preds.append('predicate u2(n: ^Node, a: Allocator):\n    n == nil or (owns n and u2(n.next, a) and n.other in a)\n')
TY={'I':'[]int','W':'[]Node','Z':'[]^Node','B':'^Big','Q':'^^Node','N':'^Node','S':'string','X':'[]string','P':'Pair','V':'Node'}
class P: pass
procs=[]
def mem(path,t,al,strong):
    e={'N':'nil','S':'""','X':'nil'}[t]
    c=[f'{path} in {al}']*3
    if t=='N': c+=[f'{path} == nil or owns {path} from {al}',f'q{R.randrange(4)}({path}, {al})',f'q{R.randrange(4)}({path}, {al})',f'owns {path} from {al}']
    if t=='S': c+=[f'{path} == "" or owns {path} from {al}']*2
    return R.choice(c)
def BYI(i): return next(q for q in procs if q.i==i)
def gen(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]
    driver=R.random()<(.15 if i<NP*4 else .6)
    if not driver:
        for j in range(R.randint(1,3)): p.params.append((f'p{j}',R.choice('NNNSSXXP')))
    p.arena={}
    for al in 'ab':
        c=R.random()
        k='borrows' if c<(.7 if driver else .25) else 'requires' if c<(.8 if driver else .33) else None
        if k: p.arena[al]=k
    for n,t in p.params:
        if t=='P':
            for f,ft in (('n','N'),('s','S'),('x','X')):
                if R.random()<.4: p.req.append(mem(f'{n}.{f}',ft,ch('a','b'),0))
        elif R.random()<.55:
            p.req.append(mem(n,t,ch('a','b'),0))
    p.ret=None if driver else R.choice([None,'N','S','X'])
    if p.ret and R.random()<.9: p.ens.append(mem('return',p.ret,ch('a','b'),0))
    p.loops=[]; p.n=0
    env=[(n,t) for n,t in p.params]
    p.lines=[]
    def var(t,env):
        c=[n for n,tt in env if tt==t]
        for n,tt in env:
            if tt=='P': c+= [n+{'N':'.n','S':'.s','X':'.x'}.get(t,'.?')] if t!='P' else []
        return R.choice(c) if c else None
    def field(env,f):
        v=var('N',env); return f'{v}.{f}' if v else None
    def callx(env,t,ind):
        c=[q for q in procs if q.ret==t]
        if not c: return None
        c2=[q for q in c if q.params]; q=R.choice(c2 if c2 and R.random()<.85 else c); args=[]
        for _,pt in q.params:
            if pt=='X' and R.random()<.25 : args.append('{'+(var('S',env) or '"l"')+', "k"}'); continue
            v=var(pt,env)
            if v is None:
                if pt=='P': return None
                v={'N':'nil','S':'"lit"','X':'nil'}[pt]
            args.append(v)
        al=ch(('a','b'),('a','b'),('a','b'),('b','a'))
        p.calls.add(q.i)
        return f'f{q.i}({", ".join(args+["k",al[0],al[1]])})'
    def expr(env,t):
        for _ in range(9):
            c=R.random(); e=None
            if t=='N': e= f'new(Node, {ch("a","b")})' if c<.35 else var('N',env) if c<.55 else field(env,ch('next','other')) if c<.75 else callx(env,t,0) if c<.95 else 'nil'
            if t=='S': e= var('S',env) if c<.2 else field(env,'name') if c<.35 else f'strings.clone({var("S",env) or chr(34)+"c"+chr(34)}, {ch("a","b")})' if c<.6 else f'strings.concatenate({{{var("S",env) or chr(34)+"d"+chr(34)}, {field(env,"name") or chr(34)+"e"+chr(34)}}}, {ch("a","b")})' if c<.7 else callx(env,t,0) if c<.85 else ch('""','"lit"')
            if t=='X': e= var('X',env) if c<.25 else field(env,'names') if c<.4 else f'{ch("make_names","make_one")}({ch("a","b")})' if c<.75 else callx(env,t,0) if c<.93 else 'nil'
            if e: return e
        return {'N':'nil','S':'""','X':'nil'}[t]
    def cond(env):
        c=R.random(); v=None
        if c<.35:
            v=var('N',env); 
            if v: return f'{v} {ch("!=","!=","==")} nil'
        if c<.5:
            v=var('S',env)
            if v: return f'{v} {ch("!=","==")} ""'
        if c<.6:
            v=var('X',env)
            if v: return f'{v} {ch("!=","==")} nil'
        if c<.75:
            v=field(env,'value')
            if v: return f'{v} {ch("!=","==","<")} {R.randrange(3)}'
        return f'k {ch("<",">","==")} {R.randrange(6)}'
    def block(env,ind,depth,n):
        env=list(env); t='\t'*ind
        for _ in range(n):
            c=R.random()
            if c<.27:
                ty=R.choice('NNSSX'); p.n+=1; nm=f'v{p.n}'
                p.lines.append(f'{t}{nm}: {TY[ty]} = {expr(env,ty)}'); p.lines.append(f'{t}_ = {nm}'); env.append((nm,ty))
                if ty=='N' and R.random()<.5: p.lines.append(f'{t}if {nm} == nil {{ return{RET} }}')
            elif c<.30:
                p.n+=1; nm=f'v{p.n}'; p.lines.append(f'{t}{nm}: Pair; _ = {nm}'); env.append((nm,'P'))
                for f,ty in (('n','N'),('s','S'),('x','X')):
                    if R.random()<.7: p.lines.append(f'{t}{nm}.{f} = {expr(env[:-1],ty)}')
            elif c<.38:
                ty=R.choice('NSX'); v=[n for n,tt in env if tt==ty and n[0]=='v']
                if v: p.lines.append(f'{t}{R.choice(v)} = {expr(env,ty)}')
            elif c<.52:
                f,ty=ch(('next','N'),('other','N'),('name','S'),('names','X')); l=field(env,f)
                if l: p.lines.append(f'{t}{l} = {expr(env,ty)}')
            elif c<.58:
                l=field(env,'value')
                if l: p.lines.append(f'{t}{l} {ch("=","+=")} {R.randrange(3)}')
            elif c<.66:
                v=var('N',env)
                if v: p.lines.append(f'{t}free({v}, {ch("a","b")})')
            elif c<.70:
                p.lines.append(f'{t}free_all({ch("a","b")})')
            elif c<.72:
                l,r=var('N',env),var('N',env)
                if l: p.lines.append(f'{t}{l}^ = {r}^')
            elif c<.84:
                e=callx(env,R.choice([None,None,'N','S','X']),0) or callx(env,None,0)
                if e: 
                    p.lines.append(f'{t}{"" if BYI(int(e[1:e.index("(")])).ret is None else "_ = "}{e}')
            elif c<.9 and depth<2:
                p.lines.append(f'{t}if {cond(env)} {{'); block(env,ind+1,depth+1,R.randint(1,2))
                if R.random()<.3: p.lines.append(f'{t}}} else {{'); block(env,ind+1,depth+1,1)
                p.lines.append(f'{t}}}')
            elif depth<2:
                inv=[]
                for al in 'ab':
                    if al in p.arena and R.random()<.5: inv.append(f'arena({al})')
                for nm,ty in env:
                    if ty!='P' and R.random()<.45: inv.append(mem(nm,ty,ch('a','b'),0))
                p.loops.append(inv)
                p.n+=1
                if R.random()<.7:
                    x=expr(env,'X'); 
                    if x=='nil': x=var('X',env) or 'make_names(a)'
                    p.lines.append(f'{t}for v{p.n} in {x} {{'); e2=env+[(f'v{p.n}e','S')]
                    p.lines[-1]=p.lines[-1].replace(f'v{p.n} in',f'v{p.n}e in')
                    p.lines.append(f'{t}\t_ = strings.clone(v{p.n}e, {ch("a","b")})')
                    e2=[(n.replace('e','e'),ty) for n,ty in e2]
                    e2[-1]=(f'v{p.n}e','S'); ro=e2
                else:
                    p.lines.append(f'{t}for v{p.n} := 0; v{p.n} < 3; v{p.n} += 1 {{'); ro=env
                block(ro,ind+1,depth+1,R.randint(1,3))
                if R.random()<.15: p.lines.append(f'{t}\tif {cond(env)} {{ {ch("break","continue")} }}')
                p.lines.append(f'{t}}}')
        # touch something
        v=var(R.choice('NS'),env)
        if v and R.random()<.7:
            isn=[ty for n,ty in env if n==v]==['N'] or v.endswith('.n')
            p.lines.append(f'{t}{v}.value += 1' if isn else f'{t}_ = strings.clone({v}, {ch("a","b")})')
        return env
    RET='' if p.ret is None else {'N':' nil','S':' ""','X':' nil'}[p.ret]
    env=block(env,1,0,R.randint(2,6))
    if p.ret: p.lines.append(f'\treturn {expr(env,p.ret)}')
    return p

def gen_focused(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    L=p.lines.append
    kind=ch('A','A','B','B','C','C','C','C') if i>=NP*5 else ch('A','B')
    p.kind=kind
    def val(vs,t,al):
        v=R.choice(vs) if vs else None
        if t=='N': return ch(f'new(Node, {al})',f'new(Node, {al})','nil',v or 'nil',v or 'nil',f'{v}.next' if v else 'nil',f'{v}.other' if v else 'nil')
        if t=='S': return ch(f'strings.clone("c", {al})',f'strings.clone("c", {al})','"lit"','""',f'{v}.name' if v else '""')
        return ch(f'make_names({al})',f'make_one({al})',f'make_one({al})','nil',f'{v}.names' if v else 'nil')
    def read(v,t='\t'):
        c=R.randrange(6)
        if c<3:
            f=ch('next','other'); p.n+=1
            L(f'{t}if r{p.n} := {v}.{f}; r{p.n} != nil {{'); L(f'{t}\tr{p.n}.value += 1')
            if R.random()<.5: L(f'{t}\t_ = strings.clone(r{p.n}.name, a)')
            L(f'{t}}}')
        elif c<4: L(f'{t}_ = strings.clone({v}.name, a)')
        else: loop(v+'.names',v,t)
    def loop(xs,v,t):
        p.n+=1; x=f'e{p.n}'; inv=[]
        if 'a' in p.arena and R.random()<.5: inv.append('arena(a)')
        for w in vs:
            if R.random()<.35: inv.append(mem(w,'N','a',0))
        p.loops.append(inv)
        L(f'{t}for {x} in {xs} {{'); L(f'{t}\t_ = strings.clone({x}, a)')
        c=R.random()
        if c<.35 and xs!='p1': L(f'{t}\t{xs} = {val(vs,"X","a")}')
        elif c<.5: L(f'{t}\t{R.choice(vs)}.names = {val(vs,"X","a")}')
        elif c<.6: L(f'{t}\tfree_all(a)')
        elif c<.7 and callee('A'): call(t+'\t')
        L(f'{t}}}')
    def callee(k,n=8):
        c=[q for q in procs if q.kind==k][-n:]
        return R.choice(c) if c else None
    def call(t='\t'):
        q=callee('A')
        if not q: return
        args=[]
        for _,pt in q.params:
            v=R.choice(vs)
            args.append(v if pt=='N' else ch('{'+f'{v}.name, "k"'+'}','{'+f'{v}.name, "k"'+'}',f'{v}.names') if pt=='X' else ch(f'{v}.name',*(ss or ['"z"'])))
        p.calls.add(q.i); L(f'{t}f{q.i}({", ".join(args+["k","a","b"])})')
    vs=[]; ss=[]
    if kind=='A':
        p.params=[('p0','N')]+([('p1',ch('N','X','S'))] if R.random()<.6 else [])
        vs=[n for n,t in p.params if t=='N']; 
        if R.random()<.12: p.req.append(mem('p0','N','a',0))
        if R.random()<.12: p.arena['a']=ch('borrows','requires')
        for v in vs: L(f'\tif {v} == nil {{ return }}')
        for n,t in p.params:
            if t=='S': L(f'\t_ = strings.clone({n}, a)')
            if t=='X': loop(n,vs[0],'\t')
        for _ in range(R.randint(1,3)):
            c=R.random(); v=R.choice(vs)
            if c<.6: read(v)
            elif c<.7: L(f'\t{v}.value = {R.randrange(3)}')
            elif c<.9:
                f,ty=ch(('next','N'),('other','N'),('name','S'),('names','X')); L(f'\t{v}.{f} = {val(vs,ty,"a")}')
            elif c<.95: L(f'\tfree({v}, a)')
            elif i>=NP*2: call()
        return p
    # B and C
    if kind=='B': p.ret='N'
    elif R.random()<.8: p.arena['a']='borrows'
    for j in range(R.randint(1,3)):
        n=f'n{j}'; q=callee('B') if kind=='C' else None
        if q and R.random()<.6: p.calls.add(q.i); L(f'\t{n} := f{q.i}(k, a, b)')
        else: L(f'\t{n} := new(Node, a)')
        L(f'\tif {n} == nil {{ return{" nil" if kind=="B" else ""} }}')
        vs.append(n)
    if R.random()<.4: L('\tst := strings.clone("s", a)'); ss.append('st')
    for _ in range(R.randint(2,6)):
        c=R.random(); v=R.choice(vs)
        if c<.3:
            f,ty=ch(('next','N'),('other','N'),('other','N'),('name','S'),('names','X')); L(f'\t{v}.{f} = {val(vs,ty,"a")}')
        elif c<.42: L(f'\tfree({v if R.random()<.8 else v+".other"}, a)')
        elif c<.47: L('\tfree_all(a)')
        elif c<.8: call()
        elif c<.85:
            m=R.randrange(3); L(f'\t{v}.value = {m}'); call(); L(f'\tif {v}.value {ch("==","!=")} {m} {{ free({ch(v,v,v+".other")}, a) }}')
        elif c<.95: read(v)
        else: p.n+=1; L(f'\tx{p.n} := {v}.names'); loop(f'x{p.n}',v,'\t')
    if kind=='B':
        L(f'\treturn {vs[0]}')
        if R.random()<.95: p.ens.append(ch(*[f'q{j}(return, a)' for j in range(4)],*[f'q{j}(return, a)' for j in range(4)],'owns return from a','return == nil or owns return from a','return in a','return in a'))
    return p

def gen_tiny(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    L=lambda x: p.lines.append(chr(9)+x)
    F=['next','other','other','name','names']
    def pool(k): return [q for q in procs if q.kind==k]
    kind='A' if i<(1 if mode=='walking' else 2)*NP else 'B' if i<4*NP else 'C'; p.kind=kind
    if mode=='borrowed' and (4*NP<=i<7*NP or i>=7*NP and R.random()<.1): return gen_returning(p)
    def val(f,vs,al='a'):
        v=R.choice(vs)
        if f in('next','other'): return ch('nil',f'new(Node, {al})',v,v,f'{v}.next',f'{v}.other',f'{v}.other')
        if f=='name': return ch('""','"l"',f'strings.clone("c", {al})',f'{v}.name')
        return ch('nil',f'make_one({al})',f'make_one({al})',f'make_names({al})',f'{v}.names')
    def read(v,f):
        p.n+=1
        if f in ('next','other'): L(f'if r{p.n} := {v}.{f}; r{p.n} != nil {{ r{p.n}.value += 1 }}')
        elif f=='name': L(f'_ = strings.clone({v}.name, b)')
        else: loop(f'{v}.names',[v],0)
    def loop(xs,vs,change):
        p.n+=1; p.loops.append(['arena(a)'] if p.arena and R.random()<.4 else [])
        L(f'for e{p.n} in {xs} {{'); L(f'{chr(9)}_ = strings.clone(e{p.n}, b)')
        if change and R.random()<.6: L(f'{chr(9)}{xs} = {val("names",vs)}')
        elif change and R.random()<.3: L(f'{chr(9)}free_all(a)')
        elif change and R.random()<.5: call(vs)
        L('}')
    def call(vs):
        c=pool('A')
        if not c: return
        q=R.choice(c); p.calls.add(q.i); args=[]
        for _,t in q.params:
            v=R.choice(vs); args.append((R.choice(vs) if len(args)==0 or R.random()<.3 else args[0].rstrip('^')) if t=='N' and q.params[0][1]=='V' else v+'^' if t=='V' else v if t=='N' else ch(f'{{{v}.name, "k"}}',f'{{{v}.name}}',f'{v}.names') if t=='X' else f'{v}.name')
        L(f'f{q.i}({", ".join(args+["k","a","b"])})')
    def walk(vs):  # through a list, the pointer can be used after the loop too
        p.n+=1; w=f'w{p.n}'; x=R.choice(vs)
        borrows=p.kind!='A' and R.random()<.8 or p.kind=='A' and R.random()<.2
        inv=[f'live {w} from {R.choice([x,x,x,w,R.choice(vs)])}'] if borrows else [f'live {w}'] if R.random()<(.85 if p.kind=='A' else .4) else [f'{w} in a'] if R.random()<.7 else []
        if p.arena and R.random()<.5: inv.append('arena(a)')
        p.loops.append(inv)
        L(f'{w} := {x}'); L(f'for i{p.n} := 0; i{p.n} < 3; i{p.n} += 1 {{'); L(f'if {w} == nil {{ break }}')
        for _ in range(R.randint(1,2)):
            c=R.random()
            if c<.3: L(f'{w}.value += 1')
            elif c<.5: read(w,R.choice(['next','other','name']))
            elif c<.6: L(ch(f'free({w}, a)',f'free({x}, a)','free_all(a)'))
            elif c<.7: f=R.choice(F); L(f'{w}.{f} = {val(f,vs+[w])}')
            elif c<.8 and p.kind=='C': call(vs+[w])
        if R.random()<.85: L(f'{w} = {ch(w+".next",w+".next",w+".other",w+".other",R.choice(vs),"new(Node, a)")}')
        L('}')
        if p.arena and R.random()<.4: L('free_all(a)'); L(f'if {w} != nil {{ {w}.value += 1 }}')
        return w
    if kind=='A':
        p.params=[('p0','N')]; vs=['p0']
        c=R.random()
        if c<.3: p.params.append(('p1','N')); vs.append('p1'); p.req.append(ch('p1 in a','p1 in a','p1 == nil or owns p1 from a')); 
        elif c<.4: p.params=[('p0','X')]; vs=[]
        elif c<.5: p.params=[('p0','S')]; vs=[]
        if R.random()<.35:
            p.params=[('p0','V'),('p1','N')]; p.req=[ch('p1 == nil or owns p1 from a','owns p1 from a','p1 in a')]
            L(ch('free(p1, a)','free(p1, a)','if p1 != nil { p1.next = nil }','if p1 != nil { p1.names = nil }'))
            for _ in range(R.randint(1,3)): read('p0',R.choice(F))
            return p
        if R.random()<.15: p.arena['a']='borrows'
        if not vs:
            L('_ = strings.clone(p0, b)') if p.params[0][1]=='S' else loop('p0',['p0'],0); return p
        for v in vs: L(f'if {v} == nil {{ return }}')
        if R.random()<.4: vs.append(walk(vs))
        c=R.random(); v=R.choice(vs)
        if c<.5: read(v,R.choice(F))
        elif c<.6: L(f'{v}.value = {R.randrange(3)}')
        elif c<.9: f=R.choice(F); L(f'{vs[-1] if R.random()<.7 else v}.{f} = {val(f,vs)}')
        else: L(ch(f'free({v}, a)','free_all(a)'))
        return p
    p.ret='N' if kind=='B' else None
    if kind=='C' : p.arena['a']='borrows'
    vs=[]
    for j in range(R.randint(1,3)):
        n=f'n{j}'; q=R.choice(pool('B')) if kind=='C' and pool('B') and R.random()<.5 else None
        if q: p.calls.add(q.i)
        L(f'{n} := '+(f'f{q.i}(k, a, b)' if q else 'new(Node, a)')); L(f'if {n} == nil {{ return{" nil" if p.ret else ""} }}'); vs.append(n)
    for _ in range(R.randint(1,3)):
        f=R.choice(F); L(f'{vs[0] if R.random()<.7 else R.choice(vs)}.{f} = {val(f,vs)}')
    if kind=='B':
        if R.random()<.5: L(f'free({ch(vs[-1],"n0.other")}, a)')
        L('return n0'); p.ens.append(ch('q0(return, a)','q1(return, a)','q2(return, a)','q3(return, a)','owns return from a','owns return from a','return in a')); return p
    def step():
        c=R.random(); v=R.choice(vs)
        if c<.4: call(vs)
        elif c<.6: L(ch(f'free({v}, a)',f'free({v}, a)',f'free({v}.other, a)',f'free({v}.next, a)','free_all(a)'))
        elif c<.75: read(v,R.choice(F))
        elif c<.82: L(f'{v}.value = 1'); call(vs); L(f'if {v}.value != 1 {{ free({v}, a) }}'); L(f'{v}.value += 1')
        elif c<.9: p.n+=1; L(f'x{p.n} := make_names(a)'); loop(f'x{p.n}',vs,1)
        else: f=R.choice(F); L(f'{v}.{f} = {val(f,vs)}')
    returning=pool('R'); borrowed=[]
    def borrow():
        q=R.choice(returning); p.calls.add(q.i); p.n+=1; b=f'b{p.n}'
        args=[R.choice(borrowed) if borrowed and R.random()<.2 else R.choice(vs) if R.random()<.8 else R.choice(vs)+R.choice(['.next','.other']) for _ in q.params]
        L(f'{b} := f{q.i}({", ".join(args+["k","a","b"])})')
        if q.ret=='S': texts.append(b); return
        if R.random()<.8: L(f'if {b} == nil {{ return }}'); borrowed.append(b)
    texts=[]
    def use():
        if texts and R.random()<.4: L(f'_ = strings.clone({R.choice(texts)}, b)'); return
        if not borrowed: return
        b=R.choice(borrowed); v=R.choice(vs); c=R.random()
        if c<.35: read(b,R.choice(F))
        elif c<.5: L(f'{b}.value += 1')
        elif c<.6: call([b,b,v])
        elif c<.7:
            L(f'{v}.value = 1'); L(ch(f'{b}.value = 2',f'for j{p.n} := 0; j{p.n} < 2; j{p.n} += 1 {{ if k == j{p.n} {{ break }}; {b}.value = 2 }}'))
            if 'for ' in p.lines[-1]: p.loops.append([]); p.n+=1
            L(f'if {v}.value != 1 {{ free({v}, a) }}'); L(f'{v}.value += 1')
        elif c<.8: L(f'if {b} == {v} {{ {ch(f"free({v}, a)",f"free({b}, a)",f"{v}.next = nil")} }}')
        elif c<.9: p.n+=1; L(f'c{p.n} := {b}.{ch("next","other")}'); L(f'if c{p.n} == nil {{ return }}'); borrowed.append(f'c{p.n}')
        else: f=R.choice(F); L(f'{ch(b,v,v)}.{f} = {val(f,[b,v])}')
    if mode=='borrowed' and returning or mode=='walking':
        for _ in range(R.randint(1,2)):
            if mode=='borrowed': borrow(); continue
            # the loop does little, so that the prover accepts it often
            p.n+=1; w=f'w{p.n}'; x=R.choice(borrowed or vs) if R.random()<.2 else R.choice(vs)
            source=ch(x,x,x,x,x,w,R.choice(vs)); inv=[f'live {w} from {source}']; inner=f'u{p.n}'
            if R.random()<.12: inv.insert(R.randrange(2),ch('arena(a)',f'owns {R.choice(vs)} from a',f'q{R.randrange(4)}({R.choice(vs)}, a)'))
            is_nested=R.random()<.25; p.loops.append(inv)
            if is_nested: p.loops.append([f'live {inner} from {ch(w,w,source,R.choice(vs))}'])
            if R.random()<.3: L(f'{R.choice(vs)}.value = 1')
            L(f'{w} := {x}'+ch('','','.next','.other')); L(f'for i{p.n} := 0; i{p.n} < 3; i{p.n} += 1 {{'); L(f'if {w} == nil {{ break }}')
            c=R.random()
            if c<.4: L(f'{w}.value += 1')
            elif c<.5: L(f'if k == i{p.n} {{ break }}; {w}.value = 2')
            elif c<.6: call([w,w,x])
            elif c<.7: L(f'if {R.choice(vs)} == {w} {{ {w}.value += 1 }}')
            elif c<.73: L(ch(f'free({w}, a)',f'free({x}, a)','free_all(a)',f'{w}.next = {x}'))
            if is_nested:
                L(f'{inner} := {ch(w,w,x)}'); L(f'for j{p.n} := 0; j{p.n} < 3 && {inner} != nil; j{p.n} += 1 {{')
                L(f'{inner}.value += 1; {inner} = {inner}.{ch("next","other")}'); L('}')
            L(f'{w} = {ch(w+".next",w+".next",w+".other",w+".other",x,R.choice(vs),"new(Node, a)")}'); L('}')
            L(f'if {w} == nil {{ return }}'); borrowed.append(w)
        if borrowed and R.random()<.6:  # something may end the loan just before the pointer is used
            b=borrowed[-1]; v=R.choice(vs); f=ch('next','other'); c=R.random()
            if c<.35: L(ch(f'free({v}, a)',f'free({v}, a)','free_all(a)'))
            elif c<.65:  # the new node is reachable only through the changed pointer
                L('m := new(Node, a)'); L(f'if m == nil {{ return }}')
                if R.random()<.5: L(f'if {v}.{f} != nil {{ return }}'); 
                L(f'{v}.{f} = m'); L(f'm2 := {b}.{f}'); L('free(m, a)'); b='m2'
            elif c<.8:  # parts of a predicate
                L(f'm := {v}.{f}'); L('if m == nil { return }'); L(f'{v}.{f} = nil' if R.random()<.3 else f'm.value = 1'); L('free(m, a)')
            else:
                L(f'{v}.value = 1'); L(ch(f'{b}.value = 2',f'for j := 0; j < 2; j += 1 {{ if k == j {{ break }}; {b}.value = 2 }}'))
                if 'for ' in p.lines[-1]: p.loops.append([])
                L(f'if {v}.value != 1 {{ free({v}, a) }}'); L(f'{v}.value += 1')
            L(f'if {b} != nil {{ {b}.value += 1 }}')
            if R.random()<.5: return p
        for _ in range(R.randint(1,4)):
            if R.random()<.45: step()
            else: use()
        use(); use(); return p
    if R.random()<.3: vs.append(walk(vs))
    for _ in range(R.randint(1,4)): step()
    read(R.choice(vs),R.choice(F))
    return p
def gen_variables(i):  # `<x>` is a variable, `<&x>` its address, both are replaced by `src`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    driver=i>=3*NP and R.random()<.7; p.kind='C' if driver else 'A'
    L=p.lines.append
    if driver or R.random()<.15: p.arena['a']='borrows'
    def contract(x): return ch(None,None,('bor',f'owns {x}'),('bor',f'owns {x}'),('req',f'owns {x}'),('bor',f'u0({x}, a)'),('bor',f'u1({x}, a)'),('req',f'u1({x}, a)'),('bor',f'u2({x}, a)'),('req',f'owns {x} from a'),('bor',f'owns {x} from a'),('req',f'{x} in a'))
    pointers=[]; cells=[]; assignable=[]; bigs=[]; numbers=[]
    def add_big(ps,cs,x):  # `x` is a pointer to `Big`
        d='<'+x[2:] if x.startswith('<&') else x
        ps+=[f'&{d}.n0',f'&{d}.n1']; cs+=[f'&{d}.link',f'&{d}.{ch("n0","n1")}.next']
    if not driver:
        for j in range(ch(1,1,2)):
            x=f'p{j}'
            if mode=='fields' and R.random()<.35:
                p.params.append((x,'B')); bigs.append(x); c=ch(None,('bor',f'owns {x}'),('bor',f'owns {x}'),('req',f'owns {x}'),('req',f'owns {x} from a'),('bor',f'owns {x} from a'),('bor',f'owns {x} and q0({x}.n0.next, a)'),('bor',f'owns {x} and {x}.n1.next in a'),('req',f'{x} in a'))
                if c: getattr(p,c[0]).append(c[1])
                L(f'\tif {x} == nil {{ return{{EMPTY}} }}'); add_big(pointers,cells,x); continue
            if R.random()<.12:
                p.params.append((x,'Q')); cells.append(x); p.bor.append(f'owns {x} and '+ch(f'({x}^ == nil or owns {x}^ from a)',f'{x}^ in a',f'q0({x}^, a)')); L(f'\tif {x}^ == nil {{ return{{EMPTY}} }}'); continue
            p.params.append((x,'N')); pointers.append(x); c=contract(x)
            if c: getattr(p,c[0]).append(c[1])
        if R.random()<.4:
            p.ret='N'; p.ens+=ch(['owns return'],['owns return from a'],['live return'],['u1(return, a)'],['u2(return, a)'],['return in a'],['return == p0'],['return == p0','owns return'])
            p.ens=[e for e in p.ens if 'p0' not in e or p.params[0][1]=='N']
    empty=' nil' if p.ret else ''
    p.lines[:]=[l.replace('{EMPTY}',empty) for l in p.lines]
    for x in pointers: L(f'\tif {x} == nil {{ return{empty} }}')
    def pick(e): return R.choice(e['p']) if e['p'] else '&g0'
    def value(e):
        v=pick(e); return ch('nil','nil',v,v,v,f'{dot(v)}.next',f'{dot(v)}.other','new(Node, a)','&g1' if R.random()<.3 else v,'gp' if R.random()<.3 else v)
    def dot(v): return '<'+v[2:] if v.startswith('<&') else v.lstrip('&')
    def call(e):
        c=[q for q in procs if q.kind=='A']
        if not c: return 'gp = nil',None
        q=R.choice(c); p.calls.add(q.i)
        args=[(R.choice(e['c']) if e['c'] else '&gp') if t=='Q' else (R.choice(e['b']) if e['b'] else '&gb') if t=='B' else pick(e) for _,t in q.params]
        return f'f{q.i}({", ".join(args+["k","a","b"])})',q.ret
    def simple(e):
        v=dot(pick(e)); c=R.random()
        if e['b'] and R.random()<.3:
            b=R.choice(e['b']); return ch(f'free({b}, a)',f'free({b}, a)',f'free(&{dot(b)}.n0, a)',f'{dot(b)}.link = {value(e)}',f'{dot(b)}.link = &{dot(b)}.n1',f'{dot(b)}.n0 = ({pick(e)})^',f'{dot(b)}.value += 1',f'if {dot(b)}.link != nil {{ {dot(b)}.link.value += 1 }}',f'gp = {dot(b)}.link')
        if e['i'] and R.random()<.2: return f'({R.choice(e["i"])})^ += 1'
        if c<.25: return f'{v}.value = {R.randrange(3)}'
        if c<.5: return f'{v}.{ch("next","next","other")} = {value(e)}'
        if c<.62: return f'free({pick(e)}, a)'
        if c<.66 and p.arena: return 'free_all(a)'
        if c<.72: return f'gp = {pick(e)}'
        if c<.78 and e['w']: return f'{R.choice(e["w"])} = {value(e)}'
        if c<.82 and e['c']: return f'({R.choice(e["c"])})^ = {value(e)}'
        if c<.86: return f'if r := {v}.{ch("next","other")}; r != nil {{ r.value += 1 }}'
        x,ret=call(e); return ('_ = ' if ret else '')+x
    def block(e,ind,n,in_loop,in_defer):
        e={k:list(v) for k,v in e.items()}; t='\t'*ind; hoist=len(p.lines); L(''); declared=[]
        for _ in range(n):
            c=R.random(); p.n+=1; x=f'v{p.n}'
            if mode=='fields' and R.random()<.35:
                if c<.2:
                    L(f'{t}{x} := new(Big, a); _ = {x}'); L(f'{t}if {x} == nil {{ {"return"+empty if not in_defer else x+" = &gb"} }}'); e['b'].append(x); add_big(e['p'],e['c'],x)
                elif c<.35:
                    declared.append((x,'Big')); L(f'{t}<!{x}: Big>; _ = <{x}>'); e['b'].append(f'<&{x}>'); add_big(e['p'],e['c'],f'<&{x}>')
                elif c<.55 and e['b']:
                    b=R.choice(e['b']); L(f'{t}{x} := &{dot(b)}.{ch("n0","n0","n1")}; _ = {x}'); e['p']+=[x,x]; e['w'].append(x)
                elif c<.7: L(f'{t}{x} := &{dot(pick(e))}.{ch("next","next","other")}; _ = {x}'); e['c']+=[x,x]
                elif c<.85: L(f'{t}{x} := &{dot(pick(e))}.value; _ = {x}'); e['i']+=[x,x]
                else:  # a number changed through one pointer is read through another
                    v=dot(pick(e)); q=pick(e); L(f'{t}{v}.value = 1'); L(t+ch(f'(&{dot(q)}.value)^ = 2',simple(e))); L(f'{t}if {v}.value != 1 {{ free({q}, a) }}'); L(f'{t}{v}.value += 1')
            elif c<.13:
                declared.append((x,'Node')); L(f'{t}<!{x}: Node>; _ = <{x}>'); e['p'].append(f'<&{x}>')
                if R.random()<.5: L(f'{t}<{x}>.next = {value(e)}')
            elif c<.18:
                declared.append((x,'^Node')); L(f'{t}<!{x}: ^Node>'); L(f'{t}<{x}> = {value(e)}'); e['c'].append(f'<&{x}>'); e['w'].append(f'<{x}>')
                L(f'{t}if <{x}> != nil {{ <{x}>.value += 1 }}')
            elif c<.26: 
                L(f'{t}{x} := new(Node, a); _ = {x}'); L(f'{t}if {x} == nil {{ {"return"+empty if not in_defer else x+" = &g0"} }}'); e['p'].append(x); e['w'].append(x)
            elif c<.34:
                y,ret=call(e)
                if ret and R.random()<.8: L(f'{t}{x} := {y}')
                else: L(f'{t}{x}: ^Node = {value(e)}')
                p.lines[-1]+=f'; _ = {x}'
                if R.random()<.7: L(f'{t}if {x} != nil {{ {x}.value = 1 }}')
                e['w'].append(x)
                if R.random()<.6 and not in_defer: L(f'{t}if {x} == nil {{ return{empty} }}'); e['p'].append(x)
            elif c<.46 and not in_defer:
                L(f'{t}defer {simple(e)}' if R.random()<.7 else f'{t}defer {{')
                if p.lines[-1].endswith('defer {'): block(e,ind+1,2,False,True); L(t+'}')
            elif c<.53 and ind<4:
                L(t+ch('{',f'if k == {R.randrange(4)} {{',f'if {pick(e)} == {pick(e)} {{')); block(e,ind+1,R.randint(1,3),in_loop,in_defer)
                if not in_defer and R.random()<.3: L(f'{t}\tif k < 5 {{ return{empty} }}')
                L(t+'}')
            elif c<.61 and ind<4:
                v=dot(pick(e)); label=ch('',f'l{p.n}: '); L(f'{t}{label}switch {ch("k","k",v+".value")} {{'); arms=ch(['0','1 ..= 2',''],['0, 3','','1 ..< 3'],['1','2'])
                for j,arm in enumerate(arms):
                    L(f'{t}case {arm}:'); block(e,ind+1,ch(1,1,2),False,in_defer)
                    if R.random()<.2: L(f'{t}\tif k == 3 {{ break }}')
                    if j<len(arms)-1 and R.random()<.3: L(f'{t}\tfallthrough')
                L(t+'}')
            elif c<.68 and e['w'] and ind<4:  # a pointer to a variable of an inner block is used after the block
                w=R.choice(e['w']); jump=ch('{','{','{',f'for i{x} := 0; i{x} < 2; i{x} += 1 {{')
                if jump!='{': p.loops.append([])
                L(t+jump); L(f'{t}\t<@{x}: Node><!{x}: Node>; <{x}>.value = 1; {w} = <&{x}>')
                if R.random()<.5: L(f'{t}\t{w}.value += 1')
                if R.random()<.3: L(f'{t}\t{w} = {value(e)}')
                if jump!='{' and R.random()<.7: L(t+'\tbreak')
                L(t+'}'); L(f'{t}if {w} != nil {{ {w}.value += 1 }}')
            elif c<.76 and ind<3:
                inv=[]
                for v in R.sample(e['w'],min(len(e['w']),2)):
                    if R.random()<.5: inv.append(ch('{0} in a','live {0} from {0}','owns {0}','{0} == nil or owns {0} from a','u1({0}, a)','q0({0}, a)').format(v.strip('<>')))
                for v in e['p']:
                    if v[:2]=='<&' and R.random()<.4: inv.append(ch('{0}.next in a','q0({0}.next, a)','{0}.next == nil or owns {0}.next from a','{0}.next == nil').format(v[2:-1]))
                if p.arena and R.random()<.4: inv.append('arena(a)')
                p.loops.append(inv); i=f'i{p.n}'; L(f'{t}for {i} := 0; {i} < 3; {i} += 1 {{'); block(e,ind+1,R.randint(1,3),True,in_defer)
                if R.random()<.3: L(f'{t}\tif {i} == k {{ {ch("break","continue")} }}')
                L(t+'}')
            else: L(t+simple(e))
        if R.random()<.5: L(f'{t}{dot(pick(e))}.value += 1')
        for x,ty in declared: p.lines[hoist]+=f'{t}<@{x}: {ty}>'
        return e
    e=block({'p':pointers,'c':cells,'w':assignable,'b':bigs,'i':numbers},1,R.randint(3,6) if driver else R.randint(1,3),False,False)
    if p.ret: L('\tresult := '+ch({'N':'p0','Q':'p0^','B':'&p0.n0'}[p.params[0][1]],pick(e),pick(e),value(e).replace('nil','gp'))); L('\treturn result')
    return p
def gen_slices(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    driver=i>=3*NP and R.random()<.7; p.kind='C' if driver else 'A'
    KINDS='IXWZS'; vs={k:[] for k in KINDS+'N'}; empty=''
    if driver or R.random()<.15: p.arena['a']='borrows'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def name(): p.n+=1; return f'v{p.n}'
    def pick(k): return R.choice(vs[k][-3:] if R.random()<.6 else vs[k]) if vs[k] else None
    def index(): return ch('0','0','0','1','1','k')
    def bounds(v): return ch('1:','1:',':1',':0','k:','1:2',':',f'1:len({v})',f':len({v})',f'k:{index()}'.replace(':0',':k'),'0:1')
    def guard(v,k,ind=1): L(f'if {v} == nil {{ return{empty} }}' if k=='N' else f'if len({v}) < {ch(1,2,2,3)} {{ return{empty} }}',ind)
    def value(k,al='a'):
        v=pick(k)
        if k=='N':
            w,z=pick('W'),pick('Z'); return R.choice(['nil',f'new(Node, {al})',v or 'nil',v or 'nil',f'&{w}[{index()}]' if w else 'nil',f'{z}[{index()}]' if z else 'nil',f'{v}.next' if v else 'nil'])
        if k=='S':
            x,w=pick('X'),pick('W'); return R.choice(['""','"lit"',f'strings.clone("cc", {al})',v or '""',f'{v}[{ch("1:",":1",":0")}]' if v else '""',f'{x}[{index()}]' if x else '""',f'{w}[{index()}].name' if w else '""'])
        if v and R.random()<.6: return v if R.random()<.4 else f'{v}[{bounds(v)}]'
        return ch('nil',*[f'make({TY[k]}, {ch(0,1,2,3,3,"k")}, {al})']*4)
    def call():
        c=[q for q in procs if q.kind=='A']
        if not c: return None,None
        q=R.choice(c[-20:]); args=[]
        for _,t in q.params:
            v=pick(t); args.append(v if v and R.random()<.8 else value(t))
        p.calls.add(q.i); return f'f{q.i}({", ".join(args+["k","a","b"])})',q.ret
    def statement(ind,in_loop):
        k=R.choice(KINDS); v=pick(k); c=R.random()
        if c<.12:
            x=name(); L(f'{x} := make({TY[k if k!="S" else "I"]}, {ch(0,2,2,3,3,"k")}, {ch("a","a","a","b")}); _ = {x}',ind); k=k if k!='S' else 'I'
            if R.random()<.85: guard(x,k,ind)
            vs[k].append(x)
        elif c<.24 and v:
            x=name(); L(f'{x} := {v}[{bounds(v)}]; _ = {x}',ind)
            if R.random()<.5: guard(x,k,ind)
            vs[k].append(x)
        elif c<.32:
            x=name(); L(f'{x}: {TY["N"]} = {value("N")}; _ = {x}',ind); guard(x,'N',ind); vs['N'].append(x)
        elif c<.38:
            x=name(); L(f'{x}: string = {value("S")}; _ = {x}',ind); vs['S'].append(x)
        elif c<.56:
            t=ch('I','X','X','W','W','W','Z','Z','N'); u=pick(t)
            if not u: return
            if t=='I': L(ch(f'{u}[{index()}] = 1',f'(&{u}[{index()}])^ += 1'),ind)
            if t=='X': L(f'{u}[{index()}] = {value("S")}',ind)
            if t=='Z': L(f'{u}[{index()}] = {value("N")}',ind)
            if t in 'WN':
                e=u if t=='N' else f'{u}[{index()}]'
                L(ch(f'{e}.next = {value("N")}',f'{e}.next = {value("N")}',f'{e}.name = {value("S")}',f'{e}.names = {value("X")}',f'(&{e}.next)^ = {value("N")}',f'{e}.value += 1',f'{e} = {{}}' if False else f'{e}.other = {value("N")}'),ind)
        elif c<.66: read(ind)
        elif c<.75 and v and not (in_loop and R.random()<.6): L(ch(f'delete({v}, a)',f'delete({v}, a)',f'delete({v}, {ch("a","b")})',f'delete({v}[{bounds(v)}], a)'),ind)
        elif c<.77 and vs['N']: L(f'free({pick("N")}, a)',ind)
        elif c<.79: L('free_all(a)',ind)
        elif c<.88:
            x,ret=call()
            if not x: return
            if ret and R.random()<.8:
                y=name(); L(f'{y} := {x}; _ = {y}',ind); 
                if R.random()<.8 or ret=='N': guard(y,ret,ind)
                vs[ret].append(y)
            else: L(('_ = ' if ret else '')+x,ind)
        elif ind<3: loop(ind)
    def read(ind=1):
        t=ch('I','X','X','W','W','Z','Z','S','N'); u=pick(t)
        if not u: return
        e=f'{u}[{index()}]' if t!='N' else u
        if t=='I': L(f'_ = {e}',ind)
        if t=='X': L(f'_ = strings.clone({e}, b)',ind)
        if t=='S': L(ch(f'_ = strings.clone({u}, b)',f'_ = {e}'),ind)
        if t in 'WN': L(ch(f'_ = strings.clone({e}.name, b)',f'if r := {e}.next; r != nil {{ r.value += 1 }}',f'_ = {e}.value'),ind)
        if t=='Z': L(f'if r := {e}; r != nil {{ r.value += 1 }}',ind)
    def loop(ind):
        saved={k:list(v) for k,v in vs.items()}; k=R.choice(KINDS[:4]); v=pick(k); inv=[]
        if not v: return
        def about(x,t): return ch('{0} in a','{0} in a','live {0} from {1}','live {0} from {1}','live {0}','owns {0} from a','{0} == nil or owns {0} from a').format(x,pick(t) if R.random()<.7 else x)
        if p.arena and R.random()<.3: inv.append('arena(a)')
        for _ in range(ch(0,1,1,2)):
            t=R.choice(KINDS+'N'); x=pick(t)
            if x: inv.append(about(x,t))
        rest=None; x=name()
        if R.random()<.5:
            p.loops.append(inv); L(f'for {x} in {v if R.random()<.5 else f"{v}[{bounds(v)}]"} {{',ind)
            L({'I':f'_ = {x}','X':f'_ = strings.clone({x}, b)','W':f'if {x}.next != nil {{ {x}.next.value += 1 }}','Z':f'if {x} != nil {{ {x}.value += 1 }}'}[k],ind+1)
        else:
            rest=x; L(f'{x} := {v}',ind); inv.append(ch('{0} in a','live {0} from '+v,'live {0} from '+v,'live {0}').format(x)); p.loops.append(inv); vs[k].append(x)
            L(f'for len({x}) > 0 {{',ind)
            if R.random()<.8: L({'I':f'{x}[0] += 1','X':f'_ = strings.clone({x}[0], b)','W':f'{x}[0].value += 1','Z':f'if r := {x}[0]; r != nil {{ r.value += 1 }}'}[k],ind+1)
        for _ in range(ch(0,0,1,2)): statement(ind+1,True)
        if rest: L(f'{rest} = {rest}[1:]',ind+1)
        L('}',ind); vs.update(saved)
        if rest and R.random()<.5: vs[k].append(v)
    if not driver:
        for j in range(ch(1,1,2,2)):
            x=f'p{j}'; t=R.choice(KINDS+'WXN'); p.params.append((x,t)); vs[t].append(x)
            e='nil'; c=ch(None,None,None,('req','{0} in a'),('req','{0} in a'),('req','owns {0} from a'),('bor','owns {0} from a'),('bor','owns {0}'),('req','{0} == nil or owns {0} from a'))
            if c: getattr(p,c[0]).append(c[1].format(x))
        if R.random()<.6:
            p.ret=R.choice(KINDS+'WXN'); free_=[x for x,_ in p.params if not any(re.search(rf'\b{x}\b',r) for r in p.req+p.bor)]; from_=' from '+R.choice(free_) if free_ else ''
            p.ens.append(ch('return in a','return in a','return == nil or owns return from a','return == nil or owns return from a','live return',f'live return{from_}',f'live return{from_}'))
    if p.ret: empty=' ""' if p.ret=='S' else ' nil'
    for x,t in p.params:
        if R.random()<.8 and t!='S' or t=='N': guard(x,t)
    if not driver or R.random()<.25:
        for _ in range(R.randint(4,9) if driver else R.randint(1,3)): statement(1,False)
        if driver: read(); read(); read()
    else:  # creates slices and pointers to them, does something dangerous and uses the pointers
        owned=[]
        for _ in range(ch(1,1,2)):
            x=name(); t=R.choice('IXWWZ'); L(f'{x} := make({TY[t]}, {ch(2,3,3)}, a)'); L(f'if {x} == nil {{ return }}'); vs[t].append(x); owned.append((x,t))
        for _ in range(ch(0,1,1,2)):
            x=name(); t=ch('N','N','S'); L(f'{x} := {"new(Node, a)" if t=="N" else "strings.clone(`cc`, a)"}'); L(f'if {x} == {"nil" if t=="N" else chr(34)*2} {{ return }}'); vs[t].append(x)
        def fill():
            x,t=R.choice(owned)
            if t=='X': L(f'{x}[{ch(0,1)}] = {pick("S") or value("S")}')
            if t=='Z': L(f'{x}[{ch(0,1)}] = {pick("N") or value("N")}')
            if t=='W': L(ch(f'{x}[{ch(0,1)}].next = {pick("N") or value("N")}',f'{x}[{ch(0,1)}].name = {pick("S") or value("S")}',f'(&{x}[{ch(0,1)}].next)^ = {pick("N") or value("N")}'))
        for _ in range(ch(0,1,1,2)): fill()
        uses=[]
        for _ in range(ch(1,1,2)):
            x,t=R.choice(owned); y=name(); c=R.random()
            if c<.3: L(f'{y} := {x}[{ch("1:",":1","0:1","1:2",":0")}]; _ = {y}'); vs[t].append(y); uses.append((y,t))
            elif c<.5 and t=='W': L(f'{y} := &{x}[{ch(0,1)}]'); vs['N'].append(y); uses.append((y,'N'))
            elif c<.65 and t in 'XZ': L(f'{y} := {x}[{ch(0,1)}]; _ = {y}'); uses.append((y,'S' if t=='X' else 'N'))
            elif c<.75 and t=='W': L(f'{y} := {x}[{ch(0,1)}].next; _ = {y}'); uses.append((y,'N'))
            else:
                e,ret=call()
                if ret: L(f'{y} := {e}; _ = {y}'); vs[ret].append(y); uses.append((y,ret))
                elif e: L(e)
            uses.append((x,t))
        def use():
            u,t=R.choice(uses); e=u if t=='N' else f'{u}[{ch(0,0,1)}]'
            if t=='N': L(f'if {u} != nil {{ '+ch(f'{u}.value += 1',f'_ = strings.clone({u}.name, b)',f'if r := {u}.next; r != nil {{ r.value += 1 }}')+' }')
            elif t=='S': L(f'_ = strings.clone({u}, b)')
            else: L(f'if len({u}) > 1 {{ '+{'I':f'{e} += 1','X':f'_ = strings.clone({e}, b)','W':ch(f'{e}.value += 1',f'_ = strings.clone({e}.name, b)',f'if r := {e}.next; r != nil {{ r.value += 1 }}'),'Z':f'if r := {e}; r != nil {{ r.value += 1 }}'}[t]+' }')
        def danger():
            x,t=R.choice(owned+uses); c=R.random()
            if t=='N': L(ch(f'free({x}, a)',f'{x}.next = {value("N")}')); return
            if t=='S': L(f'delete({x}, a)'); return
            if c<.35: L(f'delete({x}, a)')
            elif c<.5: L(f'delete({x}[{ch("1:",":1",":0","1:1")}], a)')
            elif c<.6: L('free_all(a)')
            elif c<.7 and pick('S'): L(f'delete({pick("S")}, a)')
            elif c<.8 and pick('N'): L(f'free({pick("N")}, a)')
            elif c<.9: fill()
            else:
                e,ret=call()
                if e: L(('_ = ' if ret else '')+e)
        for _ in range(ch(0,1,1,2)): danger()
        for _ in range(ch(1,2)): use()
        if R.random()<.3: danger(); use()
        if R.random()<.3: loop(1)
    if p.ret: L(f'result: {TY[p.ret]} = {value(p.ret)}'); L('return result')
    return p
def gen_returning(p):  # a pointer or a string from live parameters
    L=lambda x: p.lines.append(chr(9)+x)
    p.kind='R'; p.ret=ch('N','N','N','S'); empty='nil' if p.ret=='N' else '""'
    p.params=[('p0','N')]+([('p1','N')] if R.random()<.5 else [])
    if R.random()<.15: p.req.append(ch('p0 in a','owns p0 from a'))
    names=[n for n,_ in p.params]
    if R.random()<.15: p.arena['a']='borrows'; L('free_all(a)')
    if p.req and len(names)==1: p.req=[]
    source=names[-1] if p.req else R.choice(names); p.ens.append(ch('live return',f'live return from {source}',f'live return from {source}'))
    for v in names: L(f'if {v} == nil {{ return {empty} }}')
    def result(vs):
        v=R.choice(vs) if R.random()<.4 else source
        if p.ret=='S': return ch(f'{v}.name',f'{v}.name','"l"')
        q=[q for q in procs if q.kind=='R' and q.ret=='N']
        if q and R.random()<.25:
            q=R.choice(q); p.calls.add(q.i); return f'f{q.i}({", ".join([R.choice(vs) for _ in q.params]+["k","a","b"])})'
        return ch(v,f'{v}.next',f'{v}.other',f'{v}.other','nil','new(Node, a)' if R.random()<.3 else v)
    if R.random()<.5:
        x=source if R.random()<.8 else R.choice(names)
        p.loops.append([ch('live w','live w from '+source,'live w from '+source)])
        L(f'w := {x}'); L('for i := 0; i < 3; i += 1 {'); L('if w == nil { break }'); L('w.value += 1')
        if R.random()<.5: L(f'if k == i {{ return {result(["w"])} }}')
        L(f'w = {ch("w.next","w.other",R.choice(names))}'); L('}'); L(f'if w == nil {{ return {empty} }}'); names.append('w')
    if R.random()<.5: L(f'if k == {R.randrange(4)} {{ return {result(names)} }}')
    L(f'return {result(names)}')
    return p
def fix(p):  # loop variables can't be assigned
    ro=set(re.findall(r'(v\d+e) in',"\n".join(p.lines)))
    p.lines=[l for l in p.lines if not any(l.strip().startswith(r+' =') for r in ro)]
def src(p,run=False):
    ps=''.join(f'{n}: {TY[t]}, ' for n,t in p.params)
    return f'f{p.i} :: proc({ps}k: int, a, b: Allocator){" -> "+TY[p.ret] if p.ret else ""} {{\n'+render('\n'.join(p.lines),run)+'\n}\n'
def render(s,run):
    if mode not in ('variables','fields'): return s
    s=re.sub(r'<@(\w+): (\S+?)>',r'\1_ := stack_new(\2); defer stack_free(\1_);' if run else '',s)
    s=re.sub(r'<!(\w+): (\S+?)>',r'\1_^ = {}' if run else r'\1: \2',s)
    s=re.sub(r'<&(\w+)>',r'\1_' if run else r'&\1',s)
    return re.sub(r'<(\w+)>',r'\1_^' if run else r'\1',s)
def proof(p):
    s=f'proc f{p.i}:\n'
    for al,k in p.arena.items(): s+=f'    {k} arena({al})\n'
    for r in p.req: s+=f'    requires {r}\n'
    for r in getattr(p,'bor',[]): s+=f'    borrows {r}\n'
    for r in p.ens: s+=f'    ensures {r}\n'
    for i,inv in enumerate(p.loops):
        if inv: s+=f'    loop {i+1}:\n'+''.join(f'        invariant {x}\n' for x in inv)
    return s
nxt=0; total=0; msgs={}
for rnd in range(ROUNDS):
    old=list(procs); new=[]
    for _ in range(NP):
        p={'general':gen,'focused':gen_focused,'tiny':gen_tiny,'borrowed':gen_tiny,'walking':gen_tiny,'variables':gen_variables,'fields':gen_variables,'slices':gen_slices}[mode](nxt); nxt+=1; fix(p); new.append(p)
    procs[:]=old+new; total+=len(new)
    text=HEAD; line=text.count('\n')+1; where=[]
    for p in procs:
        t=src(p); where.append((line,line+t.count('\n'),p.i)); text+=t; line+=t.count('\n')
    open(W+'/v/a.odin','w').write(text)
    open(W+'/v/a.proof','w').write(''.join(preds)+'trusted proc make_names:\n    ensures return in a\ntrusted proc make_one:\n    ensures return in a\n'+''.join(map(proof,procs)))
    try: 
        pr=subprocess.Popen([prover,W+'/v'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True); out,err=pr.communicate(timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        os.killpg(pr.pid,9); pr.communicate(); procs[:]=old; continue
    if not re.search(r'^\d+ errors',out,re.M): print(seed,'PROVER FAILED',err[:1500],out[:300]); sys.exit(1)
    bad=set()
    for m in re.finditer(r'a\.(odin|proof)\((\d+):\d+\) (Error|Unproved): (.*)',out):
        if 'is trusted' in m[4]: continue
        if m[1]=='proof': print(seed,'PROOF ERROR',m[0]); sys.exit(1)
        for x,y,i in where:
            if x<=int(m[2])<y: bad.add(i); kk=re.sub('`[^`]*`','_',m[4])[:70]; msgs[kk]=msgs.get(kk,0)+1
    procs[:]=[p for p in procs if p.i not in bad]
BY={p.i:p for p in procs}
dr=[p.i for p in procs if not p.params and p.ret is None]
used=set(); st=list(dr)
while st:
    i=st.pop()
    if i not in used: used.add(i); st+=BY[i].calls
if opt.stats:
    for k,v in sorted(msgs.items(),key=lambda x:-x[1])[:12]: print(v,k)
RT=open(os.path.dirname(os.path.abspath(__file__))+'/runtime.odin.template').read()
open(W+'/r/rt.odin','w').write(RT.replace('DRIVERS',', '.join(f'{{{i}, f{i}}}' for i in dr)))
open(W+'/r/a.odin','w').write(HEAD+''.join(src(BY[i],True) for i in sorted(used)))
c=subprocess.run(['odin','build',W+'/r','-out:'+W+'/x','-o:none',*opt.build_flags.split()],capture_output=True,text=True)
if c.returncode: print(seed,'BUILD FAILED',c.stderr[:800]); sys.exit(1)
r=subprocess.run([W+'/x'],capture_output=True,text=True,timeout=600)
print(seed,f'accepted {len(procs)}/{total} drivers {len(dr)} used {len(used)} loops {sum(len(BY[i].loops) for i in used)} params {sum(len(BY[i].params) for i in used)}',r.stdout.strip().replace('\n',' | ')[:400],flush=True)
if 'BUG' in r.stdout or r.returncode: print('kept in',W); sys.exit(1)
shutil.rmtree(W)
