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
  indirect like `slices`, but slices and strings are often used through pointers and calls in their indices change them
  arrays   fixed arrays in variables and structures, their elements and parts, all kinds of `for ... in`, variables behave
           like in `variables`
  live     values behind owned pointers which are only live, procedures move them and return parts of them, callers lose
           their memory between the calls, variables behave like in `variables`
  literals `tiny`, `variables`, `slices` or `arrays` depending on the seed, but whole nodes are often assigned and passed
           as literals
  exits    like `literals`, but with `or_return`, `or_break`, conditional expressions, conversions of numbers, `min` and
           `max`, procedures without a result often return an error
  context  `tiny`, `borrowed`, `variables` or `slices` depending on the seed, but allocators are often from `context` or
           they are default arguments, some of them are the same arena
  iterators  loops through results of calls, which return parts of memory, new or removed nodes, or reset the arena,
           variables behave like in `variables`
  copies   `copy`, conversions of bytes to strings, addresses of literals and guards of the temporary allocator, when it
           runs, literals behave like variables in `variables` and guards reset the whole arena
  booleans contracts and invariants where a boolean decides who owns a node and whether a result exists
  elements `each` in contracts and invariants, slices and arrays are filled, changed by calls and used after memory of
           their elements could have been lost, variables behave like in `variables`
  dynamic  dynamic arrays in variables, structures and results, they grow in loops and calls while pointers to elements,
           parts and copies exist, some of them get their allocator from `context`
  builders `strings.Builder` with the delivered contracts, their texts and copies are used after writes, some procedures
           return an error which decides whether the result is owned
  returned results of calls are in memory which the caller gets back or which is owned by another result, callers use them
           after they lose a part of it, variables behave like in `variables`
  previous `old` in comparisons, conditions, predicates and after `owns`, procedures move and free nodes of a list, callers
           then lose some of them and use the others under different names, variables behave like in `variables`
  owned    `each` with ownership, elements of slices and dynamic arrays are freed, replaced, moved, removed and inserted at
           various indices, procedures go through them by all kinds of loops and give each other whole arrays or their parts
  nested   `each` in predicates and in another `each`, trees, tables and rows are made, changed, read, freed and moved to an
           arena, fixed arrays with owned elements are also copied and passed by value
  lent     elements and parts of arrays are given to procedures which own them, some don't return them or free what is there,
           callers give away several of them at once and use them under different names, variables behave like in `variables`
  aliases  pointers between variables, nodes and arrays are passed to procedures with `#no_alias`, which store different
           numbers to memory of the parameter and everywhere else, so they notice when something else leads there
  generics `tiny` or `borrowed` depending on the seed, but procedures are generic, they are called with various types and
           `when` does something else for each of them
  structures  `tiny` or `borrowed` depending on the seed, but `Node` and predicates are generic, nodes contain a number, a string or
           a structure
  library  generic procedures of `core:slice` with the delivered contracts and variadic procedures, copies, parts and elements
           are used after the original slice, its strings or the arena are lost
  numbers  comparisons of numbers in contracts, invariants and predicates, arithmetic of various types which often overflows,
           when it runs, all contracts are checked for many arguments
  bounds   `#no_bounds_check` and `#bounds_check` at various statements with `defer` and jumps, slices end at the end of a page
"""
import argparse,random,sys,os,subprocess,re,shutil
ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('seed',type=int)
ap.add_argument('--mode',choices=['general','focused','tiny','borrowed','walking','variables','fields','slices','indirect','arrays','live','literals','exits','context','iterators','copies','booleans','elements','dynamic','builders','returned','previous','owned','nested','lent','aliases','generics','structures','library','numbers','bounds'],default='tiny')
ap.add_argument('--prover',default=os.path.dirname(os.path.abspath(__file__))+'/../build/odin-prove')
ap.add_argument('--stats',action='store_true',help='print the most frequent reasons of refusal')
ap.add_argument('--build-flags',default='',help='for `odin build` of accepted procedures')
opt=ap.parse_args()
seed=opt.seed; mode=['tiny','variables','slices','arrays'][opt.seed%4] if opt.mode in ('literals','exits') else ['tiny','borrowed','variables','slices'][opt.seed%4] if opt.mode=='context' else ['tiny','borrowed'][opt.seed%2] if opt.mode in ('generics','structures') else 'slices' if opt.mode=='indirect' else opt.mode; prover=os.path.abspath(opt.prover)
NP,ROUNDS,TIMEOUT={'general':(25,8,8),'focused':(12,20,12),'tiny':(25,16,12),'borrowed':(25,16,12),'walking':(25,16,12),'variables':(25,16,12),'fields':(25,16,12),'slices':(25,16,12),'arrays':(25,16,12),'live':(25,16,12),'iterators':(25,16,12),'copies':(25,16,12),'booleans':(25,16,12),'elements':(25,16,12),'dynamic':(25,16,12),'builders':(25,16,12),'returned':(25,16,12),'previous':(25,16,12),'owned':(25,16,15),'nested':(25,16,15),'lent':(25,16,15),'aliases':(25,16,12),'library':(25,12,15),'numbers':(40,16,15),'bounds':(40,6,15)}[mode] # procedures in a round
R=random.Random(seed); W=f'{os.path.dirname(prover)}/fuzz/{opt.mode}_{seed}'
shutil.rmtree(W,ignore_errors=True); os.makedirs(W+'/v'); os.makedirs(W+'/r')
HEAD='''package fz
import "base:runtime"
import "core:strings"
%sAllocator :: runtime.Allocator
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
'''.replace('%s','import "core:sys/posix"\n' if mode in ('aliases','numbers','bounds') else '')
if mode=='library': HEAD=HEAD.replace('import "core:strings"\n','import "core:strings"\nimport "core:slice"\n')+'''touched: int
read_all :: proc(xs: ..string) { for x in xs { if len(x) > 0 { touched += int(x[0]) } } }
pick :: proc(first: string, others: ..string) -> string { res := first; for other in others { if len(other) > len(res) { res = other } }; return res }
add_all :: proc(to: ^[dynamic]$T, values: ..T) { for value in values { append(to, value) } }
'''
if mode=='numbers': HEAD+='LIMIT :: 5\n'+''.join(f'C_{t} :: struct {{ m: {t}, n: int }}\n' for t in ('int','u8','i8','i32','uint'))+'expect :: proc(ok: bool, id: int) { if !ok { posix._exit(47) } }\n'
if mode=='bounds': HEAD+='maybe :: proc(r: int) -> bool { return r < 2 }\n'
LIBRARY='''proc read_all:
proc pick:
    ensures live return
    loop 1:
        invariant live res
proc add_all:
    borrows owns to and owns to^ and each x in to^: live x
    loop 1:
        invariant owns to and owns to^ and each x in to^: live x
'''
if mode in ('variables','fields'): HEAD+='g0, g1: Node\ngp: ^Node\n'
if opt.mode=='structures': HEAD='Word :: struct { k: int, s: string, t: [2]string }\n'.join(re.split('(?<=Allocator\n)',re.sub(r'(next|other|n): \^Node',r'\1: ^Node(V)',HEAD).replace(':: struct {',':: struct($V: typeid) {').replace('value: int }\nPair','value: int, item: V }\nPair'),maxsplit=1))
if mode=='fields': HEAD+='Big :: struct { n0: Node, value: int, n1: Node, link: ^Node }\ngb: Big\n'
if mode=='arrays': HEAD+='Box :: struct { value: int, ints: [3]int, names: [2]string, links: [2]^Node, nodes: [2]Node }\ngo: Box\ntouched: u8\n'+'''make_node :: proc(a: Allocator) -> ^Node { return new(Node, a) }
use_S :: proc(s: string) { if len(s) > 0 { touched = s[0] } }
use_N :: proc(n: ^Node) { if n != nil { n.value += 1; use_S(n.name); if m := n.next; m != nil { m.value += 1 } } }
use_E :: proc(xs: [2]string) { for x in xs { use_S(x) } }
use_F :: proc(xs: [2]^Node) { for x in xs { use_N(x) } }
use_G :: proc(xs: [2]Node) { for x in xs { use_S(x.name); use_N(x.next) } }
use_X :: proc(xs: []string) { for x, i in xs { use_S(x); use_S(xs[i]) } }
use_Z :: proc(xs: []^Node) { for i in 0 ..< len(xs) { use_N(xs[i]) } }
use_W :: proc(xs: []Node) { for &x in xs { use_N(&x) } }
'''
if opt.mode=='exits': HEAD+='I8 :: i8\nI64 :: i64\nfailed: Node\nexit_value :: proc(ok: bool) -> (int, bool) { return 0, ok }\n' # `i8` can be a variable
if opt.mode=='indirect': HEAD+=''.join(f'swap_{k} :: proc(p: ^{t}, q: {t}) -> int {{ p^ = q; return 0 }}\ncut_{k} :: proc(p: ^{t}, a: Allocator) -> {t} {{ if len(p) == 0 {{ return p[:] }}; q := p[:1]; p^ = p[1:]; return q }}\n' for k,t in (('I','[]int'),('X','[]string'),('W','[]Node'),('Z','[]^Node'),('S','string')))
if mode=='iterators': HEAD+='''Cursor :: struct { n: ^Node, left: int }
next_node :: proc(c: ^Cursor, extra: int) -> (n: ^Node, i: int, ok: bool) { if c.left <= 0 || c.n == nil { return }; n = c.n; c.n = n.next; c.left -= 1; return n, c.left, true }
next_text :: proc(t: ^string, extra: int) -> (s: string, ok: bool) { if len(t) == 0 { return }; s = t[:1]; t^ = t[1:]; return s, true }
pop_node :: proc(c: ^Cursor, a: Allocator) -> (n: ^Node, ok: bool) { if c.n == nil { return }; n = c.n; c.n = n.next; return n, true }
fresh_node :: proc(c: ^Cursor, a: Allocator) -> (n: ^Node, ok: bool) { if c.left <= 0 { return }; c.left -= 1; n = new(Node, a); return n, n != nil }
reset_node :: proc(c: ^Cursor, a: Allocator) -> (n: ^Node, ok: bool) { free_all(a); if c.left <= 0 { return }; c.left -= 1; n = new(Node, a); return n, n != nil }
next_row :: proc(c: ^Cursor, xs: []string) -> (row: []string, ok: bool) #optional_ok { c.left -= 1; return xs, c.left >= 0 }
peek :: proc(n: ^Node, c: ^Cursor) -> (s: string, ok: bool) { if n == nil || c.left <= 0 { return }; c.left -= 1; return n.name, true }
'''
ITERATORS='''predicate chain(n: ^Node, a: Allocator):
    n == nil or (owns n from a and chain(n.next, a))
proc next_node:
    borrows owns c and live c^
    ensures n via old(c^)
proc next_text:
    borrows owns t and live t^
    ensures s via old(t^)
proc pop_node:
    borrows owns c and chain(c.n, a)
    ensures n == nil or owns n from a
proc fresh_node:
    borrows owns c
    ensures n == nil or owns n from a
proc reset_node:
    borrows owns c and arena(a)
    ensures n in a
proc next_row:
    borrows owns c
    ensures row via xs
proc peek:
    borrows owns c
    ensures s via n
'''
if mode=='copies': HEAD+='''use_N :: proc(n: ^Node) { if n != nil { n.value += 1; if m := n.next; m != nil { m.value += 1 } } }
own_N :: proc(n: ^Node) { n.value += 1; n.next = nil }
swap_B :: proc(p: ^[]u8, q: []u8) -> int { p^ = q; return 0 }
'''
if mode=='dynamic': HEAD='#+feature dynamic-literals\n'+HEAD+'Store :: struct { names: [dynamic]string, nodes: [dynamic]^Node, count: int }\n'
if mode=='returned': HEAD+='''Box :: struct { first, other: ^Node, text: [dynamic]u8, name: string }
use_N :: proc(n: ^Node) { if n != nil { n.value += 1; if m := n.next; m != nil { m.value += 1 } } }
drop :: proc(n: ^Node, a: Allocator) { n := n; for n != nil { m := n.next; free(n, a); n = m } }
grow :: proc(x: ^Box) { append(&x.text, "abc") }
'''
if mode=='owned': HEAD='#+feature dynamic-literals\n'+HEAD+'Leaf :: struct { value: int }\nItem :: struct { leaf: ^Leaf, text: string, is_on: bool }\ntouched: int\n'
if mode=='lent': HEAD+='Leaf :: struct { value: int }\nSlot :: struct { n: ^Leaf, value: int }\nRack :: struct { value: int, slots: [4]Slot }\ntouched: int\n'
if mode=='nested': HEAD+='''Leaf :: struct { value: int }
Link :: struct { value: int, next: ^Link }
Tree :: struct { value: int, children: []^Tree }
Twin :: struct { value: int, pair: [2]^Twin }
Table :: struct { value: int, buckets: [3]^Link }
Grid :: struct { value: int, rows: [2][2]^Leaf }
Pool :: struct { value: int, lists: [dynamic][2]^Leaf }
'''
if mode=='aliases': HEAD+='''broken :: proc() { posix._exit(47) }
mark :: proc(n: ^Node, depth: int) { if n != nil && depth > 0 { n.value = 2; mark(n.next, depth - 1); mark(n.other, depth - 1) } }
mark_all :: proc(xs: []Node) { for &x in xs { x.value = 2; mark(x.next, 3); mark(x.other, 3) } }
set_node :: proc(#no_alias n: ^Node, m: ^Node, xs: []Node) { if n != nil { n.value = 1; mark(m, 4); mark_all(xs); mark(n.next, 4); mark(n.other, 4); if n.value != 1 { broken() } } }
set_number :: proc(m: ^Node, #no_alias p: ^int, xs: []int, q: ^int) { if p != nil { p^ = 1; mark(m, 4); for &x in xs { x = 2 }; if q != nil { q^ = 2 }; if p^ != 1 { broken() } } }
set_numbers :: proc(#no_alias xs: []int, ys: []int, q: ^int, m: ^Node) { for &x in xs { x = 1 }; for &y in ys { y = 2 }; if q != nil { q^ = 2 }; mark(m, 4); for x in xs { if x != 1 { broken() } } }
set_nodes :: proc(#no_alias xs: []Node, m: ^Node, q: ^int) { for &x in xs { x.value = 1 }; mark(m, 4); if q != nil { q^ = 2 }; for &x in xs { mark(x.next, 4); mark(x.other, 4) }; for &x in xs { if x.value != 1 { broken() } } }
set_both :: proc(#no_alias n, m: ^Node, o: ^Node) { if n != nil && m != nil { n.value = 1; m.value = 3; mark(o, 4); mark(n.next, 4); mark(m.next, 4); mark(n.other, 4); mark(m.other, 4); if n.value != 1 || m.value != 3 { broken() } } }
set_listed :: proc(#no_alias n: ^Node, ms: []^Node) { if n != nil { n.value = 1; for m in ms { mark(m, 4) }; if n.value != 1 { broken() } } }
set_dynamic :: proc(#no_alias xs: [dynamic]int, ys: []int) { for &x in xs { x = 1 }; for &y in ys { y = 2 }; for x in xs { if x != 1 { broken() } } }
set_found :: proc(#no_alias n: ^Node, m: ^Node) { n.value = 1; if m.next == n { m.next.value = 2 }; if m.other == n { m.other.value = 2 }; if n.value != 1 { broken() } }
'''
ALIASES='''trusted proc broken:
proc mark:
proc mark_all:
proc set_node:
proc set_number:
proc set_numbers:
proc set_nodes:
proc set_both:
proc set_listed:
proc set_dynamic:
proc set_found:
    borrows owns n and owns m
predicate row(n: ^Node, a: Allocator):
    n == nil or (owns n from a and n.other == nil and n.name == "" and n.names == nil and row(n.next, a))
'''
PRED=dict(E='leaf',C='chain',T='tree',U='twin',B='table',R='rows',F='three',M='grid',O='pool')
if mode=='previous': HEAD+='Ends :: struct { first, last: ^Node, is_set: bool }\n'
PREVIOUS='''predicate row(n: ^Node, a: Allocator):
    n == nil or (owns n from a and row(n.next, a))
'''
RETURNED='''predicate chain(n: ^Node, a: Allocator):
    n == nil or (owns n from a and n.other == nil and n.name in a and n.names == nil and chain(n.next, a))
predicate two(p: ^Node, q: ^Node, a: Allocator):
    chain(p, a) and chain(q, a)
proc use_N:
proc drop:
    requires chain(n, a)
    loop 1:
        invariant chain(n, a)
proc grow:
    borrows owns x and owns x.text
'''
LENT_PREDS='''predicate leaf(x: ^Leaf, a: Allocator):
    x == nil or owns x from a
predicate slot(s: ^Slot, a: Allocator):
    owns s and leaf(s.n, a)
'''
NESTED_PREDS='''predicate leaf(x: ^Leaf, a: Allocator):
    x == nil or owns x from a
predicate chain(n: ^Link, a: Allocator):
    n == nil or (owns n from a and chain(n.next, a))
predicate tree(t: ^Tree, a: Allocator):
    t == nil or (owns t from a and owns t.children from a and each c in t.children: tree(c, a))
predicate twin(t: ^Twin, a: Allocator):
    t == nil or (owns t from a and each c in t.pair: twin(c, a))
predicate table(t: ^Table, a: Allocator):
    owns t from a and each c in t.buckets: chain(c, a)
predicate row(xs: []^Leaf, a: Allocator):
    owns xs from a and each x in xs: (x == nil or owns x from a)
predicate rows(xs: [][]^Leaf, a: Allocator, b: Allocator):
    owns xs from b and each x in xs: row(x, a)
predicate three(xs: [3]^Leaf, a: Allocator):
    each x in xs: leaf(x, a)
predicate grid(g: ^Grid, a: Allocator):
    owns g from a and each x in g.rows: each y in x: leaf(y, a)
predicate pool(p: ^Pool, a: Allocator):
    owns p from a and owns p.lists from a and each x in p.lists: each y in x: (y == nil or owns y from a)
'''
USED='SNEFGXZW' # kinds which have such a procedure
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
if opt.mode=='structures':  # `in` says nothing about numbers, without it strings can't be used
    for i in range(4):
        if R.random()<.7: preds[i]=preds[i].replace('owns n from a',ch('owns n from a and n.item in a','owns n from a and n.item in a and n.item in a'),1)
        preds[i]=preds[i].replace('^Node','^Node($V)')
if mode=='dynamic': preds.append('predicate st(s: Store, a: Allocator):\n    owns s.names from a and owns s.nodes from a\n')
if mode in ('variables','fields'):
    preds.append('predicate u0(n: ^Node, a: Allocator):\n    owns n and n.next in a\n')
    preds.append('predicate u1(n: ^Node, a: Allocator):\n    owns n and q0(n.next, a)\n')
    preds.append('predicate u2(n: ^Node, a: Allocator):\n    n == nil or (owns n and u2(n.next, a) and n.other in a)\n')
TY={'b':'bool','R':'(n: ^Node, ok: bool)','O':'^Box','E':'[2]string','F':'[2]^Node','G':'[2]Node','H':'[3]int','L':'^[2]^Node','M':'^[2]string','I':'[]int','W':'[]Node','Z':'[]^Node','B':'^Big','Q':'^^Node','N':'^Node','S':'string','X':'[]string','P':'Pair','V':'Node','C':'^Pair','T':'^string'}
TY|={'1':'[dynamic]int','2':'[dynamic]string','3':'[dynamic]^Node','4':'[dynamic]u8','5':'^[dynamic]int','6':'^[dynamic]string','7':'^[dynamic]^Node','8':'^[dynamic]u8','K':'^Store','i':'^int','w':'Word','A':'^strings.Builder','U':'^Box','u':'^Ends','j':'Box','J':'(first, last: ^Node)','D':'(res: strings.Builder, err: runtime.Allocator_Error)','Y':'(n: ^Node, err: runtime.Allocator_Error)'}
TY|={'sL':'[]^Leaf','dL':'[dynamic]^Leaf','pL':'^[dynamic]^Leaf','sT':'[]string','dT':'[dynamic]string','pT':'^[dynamic]string','sI':'[]Item','dI':'[dynamic]Item','pI':'^[dynamic]Item','L':'^Leaf' if mode=='owned' else '^[2]^Node','n':'int'}
if mode=='nested': TY|={'E':'^Leaf','C':'^Link','T':'^Tree','U':'^Twin','B':'^Table','R':'[][]^Leaf','F':'[3]^Leaf','M':'^Grid','O':'^Pool','sE':'[]^Leaf','sT':'[]^Tree','dE':'[dynamic]^Leaf'}
if mode=='lent': TY|={'E':'^Leaf','P':'^Slot','sS':'[]Slot','pS':'^[dynamic]Slot','K':'^Rack','sE':'[]^Leaf'}
CTX={'a':'context.allocator','b':'context.temp_allocator'}
class P:
    fails=None # the type of the error, when the procedure has no other result
    style={'a':'param','b':'param'} # `default` parameters are the same as in `CTX`, with `context` there is no parameter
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
def gen_arrays(i):  # arrays are written like variables in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    driver=i>=3*NP and R.random()<.7; p.kind='C' if driver else 'A'; empty=''
    # arrays: E strings, F pointers, G nodes, H numbers; slices: X strings, Z pointers, W nodes, I numbers
    SLICE={'E':'X','F':'Z','G':'W','H':'I'}; ELEM={'E':'S','F':'N','X':'S','Z':'N','G':'W','W':'W','H':'I','I':'I'}
    if driver or R.random()<.15: p.arena['a']='borrows'
    def L(x,ind=1): p.lines.append(chr(9)*ind+(re.sub(r'\^(\[| \{)',r'\1',x) if R.random()<.5 else x))
    def name(): p.n+=1; return f'v{p.n}'
    def pick(e,k): return R.choice(e[k][-3:] if R.random()<.6 else e[k]) if e[k] else None
    def index(): return ch('0','0','0','1','1','k')
    def add_box(e,d): e['H'].append(f'{d}.ints'); e['E'].append(f'{d}.names'); e['F'].append(f'{d}.links'); e['G'].append(f'{d}.nodes')
    def value(e,k):
        v=pick(e,k)
        if k=='N':
            f,g,z=pick(e,'F'),pick(e,'G'),pick(e,'Z')
            return R.choice(['nil','new(Node, a)',v or 'nil',v or 'nil',f'{f}[{index()}]' if f else 'nil',f'&{g}[{index()}]' if g else 'nil',f'{z}[0]' if z else 'nil',f'{v}.next' if v else 'nil'])
        if k=='S':
            f,x=pick(e,'E'),pick(e,'X'); return R.choice(['"l"','strings.clone("cc", a)',v or '""',v or '""',f'{f}[{index()}]' if f else '""',f'{x}[0]' if x else '""'])
        if k in 'EF':
            t='S' if k=='E' else 'N'; return v if v and R.random()<.5 else f'{TY[k]}{{{value(e,t)}, {value(e,t)}}}' if R.random()<.7 else TY[k]+'{}'
        if k in 'LM':
            f=pick(e,'F' if k=='L' else 'E'); return v or (f'&{f}' if f else 'nil')
        if k=='O': return v or '&go'
        f=pick(e,{'X':'E','Z':'F','W':'G','I':'H'}[k]); return v if v and R.random()<.5 else f'{f}[{ch(":",":","1:",":1",":0","k:")}]' if f else 'nil'
    def call(e):
        c=[q for q in procs if q.kind=='A']
        if not c: return None,None
        q=R.choice(c[-20:]); p.calls.add(q.i); return f'f{q.i}({", ".join([value(e,t) for _,t in q.params]+["k","a","b"])})',q.ret
    def use(e,ind):
        k=ch('N','N','S','X','Z','W','I','E','F','G','H'); v=pick(e,k)
        if not v: return
        def node(x): return ch(f'{x}.value += 1',f'_ = strings.clone({x}.name, b)',f'if r := {x}.next; r != nil {{ r.value += 1 }}')
        x=v if k in 'NS' else f'{v}[{index()}]'
        if k=='N': L(f'if {v} != nil {{ {node(v)} }}',ind)
        elif k=='S': L(ch(f'_ = strings.clone({v}, b)',f'if {v} == "cc" {{ return{empty} }}'),ind)
        else: L(('' if k in 'EFGH' else f'if len({v}) > 1 {{ ')+{'S':f'_ = strings.clone({x}, b)','N':f'if r := {x}; r != nil {{ r.value += 1 }}','W':node(x),'I':f'{x} += 1'}[ELEM[k]]+('' if k in 'EFGH' else ' }'),ind)
    def store(e,ind):
        k=ch('E','E','F','F','F','G','X','Z','W','N'); v=pick(e,k)
        if not v: return
        x=v if k=='N' else f'{v}[{index()}]'
        if k in 'GWN': L(ch(f'{x}.next = {value(e,"N")}',f'{x}.next = {value(e,"N")}',f'{x}.name = {value(e,"S")}'),ind)
        elif k in 'EF' and R.random()<.25: L(f'{v} = {value(e,k)}',ind)
        else: L(f'{x} = {value(e,ELEM[k])}',ind)
    def danger(e,ind):
        c=R.random(); n,s,o=pick(e,'N'),pick(e,'S'),pick(e,'O')
        if c<.3 and n: L(f'free({n}, a)',ind)
        elif c<.45 and s: L(f'delete({s}, a)',ind)
        elif c<.6 and o: L(f'free({o}, a)',ind)
        elif c<.68: L('free_all(a)',ind)
        elif c<.72 and pick(e,'X'): L(f'delete({pick(e,"X")}, a)',ind)
        elif c<.88:
            x,ret=call(e)
            if x: L(('_ = ' if ret else '')+x,ind)
        else: store(e,ind)
    def derive(e,ind):
        x=name(); k=ch('E','E','F','F','F','G','G','H'); v=pick(e,k); c=R.random()
        if not v: return
        if c<.35:
            L(f'{x} := {v}[{ch(":",":","1:",":1",":0","k:")}]; _ = {x}',ind); e[SLICE[k]]+=[x,x]
        elif c<.55 and k=='G': L(f'{x} := &{v}[{index()}]; _ = {x}',ind); e['N']+=[x,x]
        elif c<.75 and k in 'EF': L(f'{x} := {v}[{index()}]; _ = {x}',ind); e[ELEM[k]]+=[x,x]
        elif c<.85 and k in 'EF':
            L(f'<!{x}: {TY[k]}>; <{x}> = {v}',ind); declared.append((x,TY[k])); e[k]+=[f'<{x}>']*2
        else:
            y,ret=call(e)
            if ret: L(f'{x} := {y}; _ = {x}',ind); e[ret]+=[x,x]
            elif y: L(y,ind)
    declared=[]
    def loop(e,ind):
        e={k:list(v) for k,v in e.items()}; x=name(); inv=[]; k=ch('E','F','F','G','H','X','Z','W','I'); v=pick(e,k); c=R.random()
        if not v: return
        if p.arena and R.random()<.25: inv.append('arena(a)')
        for _ in range(ch(0,1,1,2)):
            t=ch('N','S','X','Z','W','I','O'); y=pick(e,t)
            if y and re.fullmatch(r'\w+',y): inv.append(ch('{0} in a','{0} in a','live {0} from {0}','live {0} from {0}','live {0}','owns {0} from a','owns {0}').format(y))
        p.loops.append(inv)
        if c<.35:
            i_=ch('',f', i{x}'); L(f'for {x}{i_} in {v} {{',ind); L(f'_ = {x}{f"; _ = i{x}" if i_ else ""}',ind+1)
            if ELEM[k] in 'SN': e[ELEM[k]]+=[x,x]
            elif k in 'GW': L(f'{chr(9)}if {x}.next != nil {{ {x}.next.value += 1 }}',ind)
        elif c<.6:
            L(f'for &{x} in {v} {{',ind); L(f'_ = {x}',ind+1)
            if ELEM[k]=='W': e['N']+=[f'(&{x})']
            elif ELEM[k]=='I': L(f'{chr(9)}{x} += 1',ind)
            else:
                e[ELEM[k]]+=[x]
                if R.random()<.7: L(f'{chr(9)}{x} = {value(e,ELEM[k])}',ind)
        else:
            i_=f'i{x}'; o=pick(e,'O') or pick(e,'N')
            L(f'for {i_} in {ch("0 ..< len("+v+")","0 ..< len("+v+")","0 ..= 1",f"0 ..< {o}.value" if o else "0 ..< 1",f"0 ..= {o}.value" if o else "0 ..= 1")} {{',ind)
            y=f'{v}[{i_}]'
            L(chr(9)+{'S':f'_ = strings.clone({y}, b)','N':f'if r := {y}; r != nil {{ r.value += 1 }}','W':f'{y}.value += 1','I':f'{y} += 1'}[ELEM[k]],ind)
            if R.random()<.5 and ELEM[k] in 'SN': L(f'{chr(9)}{y} = {value(e,ELEM[k])}',ind)
        for _ in range(ch(0,1,1,2)): ch(danger,danger,store,use)(e,ind+1)
        if R.random()<.5: use(e,ind+1)
        if R.random()<.15: L(ch('break','continue'),ind+1)
        L('}',ind)
    def block(e,ind,n):
        nonlocal declared
        e={k:list(v) for k,v in e.items()}; t='\t'*ind; hoist=len(p.lines); L(''); outer,declared=declared,[]
        for _ in range(n):
            c=R.random(); x=name()
            if c<.1:
                k=ch('E','F','F','G','H'); L(f'<!{x}: {TY[k]}>; _ = <{x}>',ind); declared.append((x,TY[k])); e[k]+=[f'<{x}>']*2
                if k in 'EF' and R.random()<.7: L(f'<{x}>[{index()}] = {value(e,ELEM[k])}',ind)
            elif c<.15: L(f'<!{x}: Box>; _ = <{x}>',ind); declared.append((x,'Box')); add_box(e,f'<{x}>')
            elif c<.23: L(f'{x} := new(Box, a); _ = {x}',ind); L(f'if {x} == nil {{ return{empty} }}',ind); e['O']+=[x,x]; add_box(e,x)
            elif c<.31: L(f'{x} := new(Node, a); _ = {x}',ind); L(f'if {x} == nil {{ return{empty} }}',ind); e['N']+=[x,x]
            elif c<.36: L(f'{x} := strings.clone("cc", a); _ = {x}',ind); L(f'if {x} == "" {{ return{empty} }}',ind); e['S']+=[x,x]
            elif c<.5: derive(e,ind)
            elif c<.59: store(e,ind)
            elif c<.67: danger(e,ind)
            elif c<.87 and ind<3: loop(e,ind)
            elif c<.93 and ind<3:  # something from the inner block is used after it
                k=ch('N','X','Z','W','I'); L(f'{x}: {TY[k]}; _ = {x}',ind); L('{',ind); inner={q:list(w) for q,w in e.items()}
                y={'X':'E','Z':'F','W':'G','I':'H','N':'G'}[k]; z=name(); L(f'<@{z}: {TY[y]}><!{z}: {TY[y]}>',ind+1)
                L(f'{x} = '+(f'&<{z}>[0]' if k=='N' else f'<{z}>[{ch(":","1:")}]'),ind+1); inner[y]+=[f'<{z}>']*3; inner[k]+=[x,x]; use(inner,ind+1); store(inner,ind+1)
                if R.random()<.3: L(f'{x} = {value(e,k)}',ind+1)
                L('}',ind); e[k]+=[x,x]
            else: use(e,ind)
        for _ in range(ch(1,2,2) if ind==1 else 1): use(e,ind)
        for x,ty in declared: p.lines[hoist]+=f'{t}<@{x}: {ty}>'
        declared=outer
        return e
    e={k:[] for k in 'NSOEFGHXZWILM'}
    if R.random()<.3: add_box(e,'go')
    if not driver:
        for j in range(ch(1,1,2)):
            x=f'p{j}'; t=ch('N','S','O','O','X','Z','W','I','E','F','L','M'); p.params.append((x,t))
            if t in 'EF': e[t].append(f'<c{x}>'); L(f'<@c{x}: {TY[t]}><!c{x}: {TY[t]}>; <c{x}> = {x}')  # parameters aren't addressable
            else: e[t].append(x)
            c=None if t in 'EF' else ch(None,None,None,('req','{0} in a'),('req','{0} in a'),('req','owns {0} from a'),('bor','owns {0} from a'),('bor','owns {0}'),('bor','owns {0}'))
            if c: getattr(p,c[0]).append(c[1].format(x))
            if t=='O': add_box(e,x)
            if t=='L': e['F'].append(f'{x}^')
            if t=='M': e['E'].append(f'{x}^')
        if R.random()<.5:
            p.ret=ch('N','N','S','X','Z','W','I','E','F'); empty=f' {TY[p.ret]}{{}}' if p.ret in 'EF' else ' ""' if p.ret=='S' else ' nil'
            free_=[x for x,_ in p.params if not any(re.search(rf'\b{x}\b',r) for r in p.req+p.bor)]; from_=' from '+R.choice(free_) if free_ else ''
            if p.ret not in 'EF': p.ens.append(ch('return in a','return in a','live return',f'live return{from_}',f'live return{from_}',f'live return{from_}'))
        for x,t in p.params:
            if t in 'NOLM': L(f'if {x} == nil {{ return{empty} }}')
    def scenario():  # stores pointers to arrays, does something dangerous and uses the arrays
        L(''); hoist=len(p.lines)-1; e.update({k:[] for k in e}); arrays=[]; ps=[]; ss=[]; in_arena=R.random()<.4
        for _ in range(ch(1,1,2)):
            x=name(); k=ch('E','E','F','F','F','G','O','B')
            if k in 'OB':
                if k=='O': L(f'{x} := new(Box, a); _ = {x}'); L(f'if {x} == nil {{ return }}'); d=x; e['O'].append(x)
                else: L(f'<!{x}: Box>; _ = <{x}>'); declared.append((x,'Box')); d=f'<{x}>'
                add_box(e,d); arrays.extend([('E',f'{d}.names'),('F',f'{d}.links'),('G',f'{d}.nodes')])
            else: L(f'<!{x}: {TY[k]}>; _ = <{x}>'); declared.append((x,TY[k])); arrays.append((k,f'<{x}>')); e[k].append(f'<{x}>')
        for _ in range(ch(1,1,2)):
            x=name(); L(f'{x} := {"make_node" if in_arena else "new"}({"" if in_arena else "Node, "}a)'); L(f'if {x} == nil {{ return }}'); ps.append(x); e['N'].append(x)
        x=name(); L(f'{x} := '+('make_names(a)[0]' if in_arena else 'strings.clone("cc", a)')); L(f'if {x} == "" {{ return }}'); ss.append(x); e['S'].append(x)
        def fill():
            k,v=R.choice(arrays); x=f'{v}[{ch(0,1)}]'
            if k=='G': L(ch(f'{x}.next = {R.choice(ps)}',f'{x}.name = {R.choice(ss)}'))
            else: L(f'{x} = {R.choice(ss if k=="E" else ps)}')
            return k,v
        filled=[fill() for _ in range(ch(1,1,2))]; uses=list(filled)
        for _ in range(ch(0,1,1,2)):
            k,v=R.choice(uses[-2:]) if R.random()<.7 else R.choice(filled); x=name(); c=R.random()
            if k not in 'EFG': continue
            if c<.4: L(f'<!{x}: {TY[k]}>; <{x}> = {v}'); declared.append((x,TY[k])); uses.append((k,f'<{x}>'))
            elif c<.8: L(f'{x} := {v}[{ch(":",":","1:",":1")}]; _ = {x}'); uses.append((SLICE[k],x))
            elif k=='G': L(f'{x} := &{v}[{ch(0,1)}]'); uses.append(('N',x))
            else: L(f'{x} := {v}[{ch(0,1)}]; _ = {x}'); uses.append((ELEM[k],x))
        def bad():
            c=R.random()
            if in_arena and c<.7: L('free_all(a)')
            elif c<.4: L(f'free({R.choice(ps)}, a)')
            elif c<.65: L(f'delete({ss[0]}, a)')
            elif c<.75 and e['O']: L(f'free({e["O"][0]}, a)')
            elif c<.8: L('free_all(a)')
            elif c<.9: fill()
            else:
                x,ret=call(e)
                if x: L(('_ = ' if ret else '')+x)
        def look(ind=1):
            k,v=R.choice(uses); c=R.random(); x=f'{v}[{ch(0,1)}]' if k not in 'NS' else v
            o='S' if ELEM.get(k,k)=='S' else ch('N','N','S') if k in 'NWG' else 'N'
            if k in 'NWG': x+='.name' if o=='S' else '.next'
            y=name(); g=f'if {v} != nil {{ ' if k=='N' else f'if len({v}) > 1 {{ ' if k in 'XZW' else ''; tail=' }' if g else ''
            text=f'_ = strings.clone({x}, b)' if o=='S' else f'if {y} := {x}; {y} != nil {{ {y}.value += 1 }}'
            q=[q for q in procs if q.kind=='A' and len(q.params)==1 and q.params[0][1]==k]
            if c<.5: text=f'use_{k}({v})'; g=tail=''
            elif c<.6 and q: q=R.choice(q); p.calls.add(q.i); text=f'{"_ = " if q.ret else ""}f{q.i}({v}, k, a, b)'; g=tail=''
            L(g+text+tail,ind)
        if R.random()<.35:  # the same in a loop
            k,v=R.choice([u for u in uses if u[0] not in 'NS'] or [('E',arrays[0][1])]); x=name(); t=ELEM[k]; p.loops.append([]); j=name()
            L(ch(f'for {x} in {v} {{',f'for {x} in {v} {{',f'for {j} in 0 ..< 2 {{'))
            if ' in 0 ..<' in p.lines[-1]: L(f'if {j} >= len({v}) {{ break }}',2); L(f'<@{x}: {TY[t if t!="W" else "V"]}><!{x}: {TY[t if t!="W" else "V"]}>; <{x}> = {v}[{j}]',2); x=f'<{x}>'
            L(f'_ = strings.clone({x}, b)' if t=='S' else f'if r := {x}{".next" if t=="W" else ""}; r != nil {{ r.value += 1 }}',2)
            c=R.random(); z=name(); o='S' if k in 'EX' else 'N'
            L(f'{z} := '+('strings.clone("dd", a)' if o=='S' else 'new(Node, a)')+f'; _ = {z}',2)
            if c<.6 and k in 'EFG':
                L(f'{v}[1]{ch(".next",".next") if k=="G" else ""} = {z}',2)
            if R.random()<.6: L(f'delete({z}, a)' if o=='S' else f'free({z}, a)',2)
            L('}')
        else:
            for _ in range(ch(0,1,1)): bad()
        for _ in range(ch(1,2,2)): look()
        for x,ty in declared: p.lines[hoist]+=f'\t<@{x}: {ty}>'
    if driver and R.random()<.7: scenario()
    else: e=block(e,1,R.randint(4,8) if driver else R.randint(1,3))
    if p.ret:
        e={k:[x for x in v if '<' not in x and not re.match(r'v\d',x) or R.random()<.3 and re.fullmatch(r'v\d+',x) and any(re.match(rf'\t{x}(: | := )',l) for l in p.lines)] for k,v in e.items()}
        L(f'result: {TY[p.ret]} = {value(e,p.ret)}'); L('return result')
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
def literalize(p):  # replaces assignments of fields by assignments of literals
    FIELDS=['next','other','name','names','value']
    def copy(v,changed):
        c=R.random(); fs=dict(changed); rest=[f for f in FIELDS if f not in fs]
        if c<.35: rest=R.sample(rest,ch(0,0,1,2))
        for f in rest: fs[f]=f'{v}.{f}'
        if R.random()<.2 and 'next' in rest and 'other' in rest: fs['next'],fs['other']=f'{v}.other',f'{v}.next'
        if len(fs)==5 and R.random()<.3: return '{'+', '.join(fs[f] for f in FIELDS)+'}'
        return '{'+', '.join(f'{f} = {fs[f]}' for f in R.sample(list(fs),len(fs)))+'}'
    out=[]; uses=[]
    for l in p.lines:
        m=re.fullmatch(r'(\t*)(\w+|<\w+>|[\w.<>^]+\[\w+\])\.(next|other|name|names) = ([^;]+)',l)
        if m and not (mode=='arrays' and m[3]=='names') and R.random()<.6:  # only `Box` has such an array
            t,v,f,e=m.groups(); whole=v+'^' if re.fullmatch(r'\w+',v) and v not in ('g0','g1') else v; lit=copy(v,{f:e})
            if R.random()<.4:
                p.n+=1; x=f'l{p.n}n'; out.append(f'{t}{x} := Node{lit}; _ = {x}'); uses.append((len(out),x)); out.append(f'{t}{whole} = {x}')
            else: out.append(f'{t}{whole} = {ch("","Node")}{lit}')
            continue
        out.append(re.sub(r'(\bf\d+\()(\w+)\^',lambda m: m[1]+ch('','Node')+copy(m[2],{}) if R.random()<.7 else m[0],l))
    added={}
    for i,x in uses:  # the copy is used later in the same block, with its indentation, which the parser of Odin needs
        depth=0; places=[]
        for j in range(i,len(out)):
            if j>i and depth==0 and not re.match(r'\s*(break|continue|return|fallthrough)\b',out[j-1]): places.append(j)
            if re.match(r'\s*case\b',out[j]) and depth==0: places=[q for q in places if q!=j]; break
            depth+=out[j].count('{')-out[j].count('}')
            if depth<0: break
        for j in R.sample(places,min(len(places),2)):
            y=ch('next','next','other'); t=re.match(r'\t*',out[i-1])[0]; added.setdefault(j,[]).append(t+ch(f'if {x}.{y} != nil {{ {x}.{y}.value += 1 }}',f'_ = strings.clone({x}.name, b)',f'if {x}.{y} != nil {{ free({x}.{y}, a) }}' if R.random()<.3 else f'_ = {x}'))
    p.lines=[l for j,o in enumerate(out) for l in added.get(j,[])+[o]]
def indirect(p):  # uses variables with slices and strings through pointers
    kinds=dict(p.params); pointers=set(); out=[]
    def other(k): return R.choice([v for v in kinds if kinds[v]==k])
    for l in p.lines:
        for v in sorted(pointers):
            if R.random()<.7: l=re.sub(rf'(?<![\w.]){v}\[',f'{v}_[',l); l=l.replace(f'len({v})',f'len({v}_)')
            if R.random()<.12: l=re.sub(rf'(?<![\w.])({v}_?\[)([01])(?=[\]:])',lambda m: f'{m[1]}swap_{kinds[v]}(&{v}, {other(kinds[v])}) + {m[2]}',l,count=1)
        out.append(l); m=re.match(r'\t(v\d+)(?:: string = | := )([^;]*)',l)
        if m:
            v,e=m.groups(); k=None
            if ': string =' in l or e.startswith('strings.clone'): k='S'
            elif c:=re.match(r'make\((\[\]\^?\w+)',e): k={'[]int':'I','[]string':'X','[]Node':'W','[]^Node':'Z'}[c[1]]
            elif c:=re.match(r'f(\d+)\(',e): k=BYI(int(c[1])).ret
            elif c:=re.fullmatch(r'(\w+?)_?(\[.*:.*\])?',e): k=kinds.get(c[1])
            if k and k in 'IXWZS':
                kinds[v]=k
                if R.random()<.6: pointers.add(v); out.append(f'\t{v}_ := &{v}; _ = {v}_')
        elif pointers and re.match(r'\t[^\t]',l) and not l.endswith('{') and not l.startswith('\treturn') and R.random()<.15:
            v=R.choice(sorted(pointers)); k=kinds[v]; p.n+=1; x=f'v{p.n}'
            if R.random()<.5: out.append(f'\t{v}_^ = {other(k)}{ch("","",f"[1:]" if k=="S" else "[:0]")}')
            else: out.append(f'\t{x} := cut_{k}(&{v}, a); _ = {x}'); kinds[x]=k
    if p.kind=='C' and p.ret is None and R.random()<.5:  # the index replaces the slice, which is then freed or shorter
        p.n+=3; v,w,x=(f'v{p.n-j}' for j in range(3)); k=ch('W','W','X'); t=TY[k]; u=ch(v,f'{v}_',f'{v}[:]',f'{v}[0:]'); swap=f'swap_{k}({v}_, {w})'
        def L(*ls): out.extend('\t'+l for l in ls)
        L(f'{v} := make({t}, {ch(1,3)}, a)',f'if {v} == nil {{ return }}',f'{w} := make({t}, 3, a)',f'if {w} == nil {{ return }}',f'{v}_ := &{v}; {v}o := {v}; _ = {v}o')
        read=lambda e: f'_ = strings.clone({e}{".name" if k=="W" else ""}, b)'
        c=R.random()
        if c<.4: L(f'{x} := {u}[{swap}{ch(""," + 1")}:]',f'delete({ch(w,v+"o",v)}, a)',f'if len({x}) > 0 {{ {read(x+"[0]")} }}')
        elif c<.7: L(read(f'{u}[{swap} + 2]'))
        else:
            p.loops.append(ch([],[f'{v} in a'])); y=f'{x}e'; L(f'for {y} in {v}{ch("[:]","[0:]","[1:]","[k:]")} {{',f'\t{read(y)}',f'\t{ch(f"{v} = {w}[2:]",f"{v}_^ = {w}[2:]",f"_ = {swap}")}','}')
            if R.random()<.3: L(f'delete({w}, a)')
    p.lines=out
def gen_live(i):  # variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.bor=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    p.kind='A' if i<4*NP or i%5==0 else 'C'; vs={k:[] for k in 'NSCTQ'}; places=[]  # `places` are pairs of a pointer and its kind
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def name(): p.n+=1; return f'v{p.n}'
    def fields(c,k): return [(f'{c}.n','N'),(f'{c}.s','S')] if k=='C' else [(f'{c}^','S' if k=='T' else 'N')]
    def inner(k): return [x for c,t in places for x,y in fields(c,t) if y==k]
    def pick(k): xs=vs[k]+inner(k)*2; return R.choice(xs) if xs else None
    def value(k):
        x=pick(k)
        if k=='N': return ch('nil',x or 'nil',x or 'nil',x or 'nil')
        return ch('"lit"',x or '""',x or '""',f'{x}[:1]' if x else '""')
    def use(x,k,ind=1):
        if k=='S': L(f'_ = strings.clone({x}, b)',ind); return
        m=name(); L(f'if {m} := {x}; {m} != nil {{ '+ch(f'{m}.value += 1',f'_ = strings.clone({m}.name, b)',f'if r := {m}.next; r != nil {{ r.value += 1 }}')+' }',ind)
    def call(ind=1,wanted=None):
        qs=[q for q in procs if q.kind=='A' and all(t in 'NS' or any(t==u for _,u in places) for _,t in q.params) and (not wanted or q.ret==wanted)]
        if not qs: return None,None
        q=R.choice(qs[-15:]); p.calls.add(q.i); args=[]
        for _,t in q.params: args.append(value(t) if t in 'NS' else R.choice([c for c,u in places if u==t]))
        return f'f{q.i}({", ".join(args+["k","a","b"])})',q.ret
    def step(c,k,ind=1):  # moves one of the values
        x,t=R.choice(fields(c,k)); m=name()
        if t=='N': L(f'if {m} := {x}; {m} != nil {{ {x} = {m}.{ch("next","next","other")} }}',ind)
        else: L(f'if len({x}) > 0 {{ {x} = {x}[1:] }}',ind)
    def change(ind=1):
        c,k=R.choice(places); x,t=R.choice(fields(c,k)); e=R.random()
        if e<.35: step(c,k,ind)
        elif e<.5: L(f'{x} = {value(t)}',ind)
        elif e<.55 and k=='C': L(f'{c}.n, {c}.s = {value("N")}, {value("S")}',ind)
        elif e<.75 and t=='N': L(f'if {x} != nil {{ {c}{".s" if k=="C" else "^.name"} = {ch(chr(34)*2,x.replace("^","")+"^.name" if k!="C" else x+".name")} }}',ind)
        else:
            e,ret=call(ind)
            if e: m=name(); L(f'{m} := {e}; _ = {m}' if ret else e,ind); ret and ind==1 and vs[ret].append(m)
    if p.kind=='A' and R.random()<.12:  # moves one string between places
        p.params=[('p0','C'),('q','S')]; e=ch('q','p0.n.name','p0.n.name'); p.scenario=True; p.lines=['\tif p0.n != nil { p0.s = '+e+' }']
        p.bor=['owns p0']+ch(['live p0^'],['live p0^'],['live p0.n','live p0.s'],['live p0.n','live p0.s']); return p
    if p.kind=='A':
        for j in range(ch(1,1,1,2)):
            c=f'p{j}'; k=ch('C','C','T','Q'); p.params.append((c,k)); places.append((c,k))
            live=[f'{c}^'] if k!='C' or R.random()<.5 else R.sample([f'{c}.n',f'{c}.s'],ch(1,2,2)); end=R.random()
            if end<.1 and k!='C': p.bor.append(f'{c} == nil or (owns {c} and live {c}^)'); L(f'if {c} == nil {{ return{{}} }}')
            else:
                p.bor.append(f'owns {c}')
                for x in live:
                    w=R.random()
                    if w<.75: p.bor.append(f'live {x}')
                    else: p.req.append(f'live {x}'); w<.85 and p.ens.append(f'live {x} from {R.choice(live)}')
            p.sources=getattr(p,'sources',[])+live
        if R.random()<.35:
            t=ch('N','N','S'); p.params.append(('q',t)); vs[t].append('q'); w=ch(None,None,'owns q from a','q in a'); 
            if w: p.req.append(w)
            else: p.sources.append('q')
        if R.random()<.12: p.arena['a']='borrows'
        if R.random()<.75: p.ret=ch('N','S'); p.ens.append(f'live return from {R.choice(p.sources)}' if R.random()<.8 else 'live return')
        p.lines=[l.replace('{}','' if not p.ret else ' nil' if p.ret=='N' else ' ""') for l in p.lines]
        r=None
        if p.ret and R.random()<.7: r=name(); L(f'{r}: {TY[p.ret]} = {pick(p.ret) or value(p.ret)}; _ = {r}'); vs[p.ret].append(r)
        for _ in range(ch(0,1,1,1,2)):
            e=R.random(); n=pick('N')
            if e<.7: change()
            elif e<.8 and n: L(f'if {n} != nil {{ {n}.value += 1 }}')
            elif e<.86 and n: L(f'if {n} != nil {{ {n}.{ch("next = nil","name = "+chr(34)*2,f"next = {n}")} }}')
            elif e<.92: L(ch(f'free({n or "nil"}, a)','free_all(a)' if p.arena else f'delete({pick("S") or chr(34)*2}, a)'))
            else:
                p.loops.append(p.bor+[x for x in p.req if x.startswith('live')] if R.random()<.7 else [x if not x.startswith('live') else f'{x} from {R.choice(p.sources)}' for x in p.bor]); m=name()
                if any(' or ' in x for x in p.loops[-1]): p.loops[-1]=[]
                L(f'for {m} := 0; {m} < 2; {m} += 1 {{'); change(2); L('}')
        if p.ret: L(f'return {r if r and R.random()<.6 else value(p.ret)}')
        return p
    p.arena['a']='borrows'; owned=[]; moving=[q for q in procs if hasattr(q,'scenario')]
    if moving and R.random()<.12:  # loses the string which could have been moved
        q=R.choice(moving); p.calls.add(q.i)
        for l in ('n := new(Node, a)','if n == nil { return }','s0, s1 := strings.clone("ab", a), strings.clone("cd", a)','if s0 == "" || s1 == "" { return }','<@c: Pair><!c: Pair>'): L(l)
        if R.random()<.6: L('n.name = s1')
        L('<c> = {n = n, s = s0}'); L(f'f{q.i}(<&c>, {ch("s1","s1","nil")}, k, a, b)'.replace('nil','""')); L(f'delete({ch("s1","s1","s0")}, a)'); L(f'_ = strings.clone({ch("<c>.s","<c>.s","<c>.n.name")}, b)'); return p
    for j in range(ch(1,2,2)):
        n=f'n{j}'; L(f'{n} := new(Node, a)'); L(f'if {n} == nil {{ return }}'); owned.append((n,'N')); vs['N'].append(n)
    for j in range(ch(1,1,2)):
        x=f's{j}'; L(f'{x} := strings.clone("abc", a)'); L(f'if {x} == "" {{ return }}'); owned.append((x,'S')); vs['S'].append(x)
    for n in vs['N']:
        if R.random()<.6: L(f'{n}.{ch("next","next","other")} = {R.choice(vs["N"])}')
        if R.random()<.4: L(f'{n}.name = {R.choice(vs["S"])}')
    for j in range(ch(1,1,2)):
        k=ch('C','C','T','Q'); x=f'c{j}'; t=TY[k][1:]
        L(f'<@{x}: {t}><!{x}: {t}>'); L(f'<{x}> = '+{'C':f'{{n = {R.choice(vs["N"])}, s = {R.choice(vs["S"])}}}','T':R.choice(vs['S']),'Q':R.choice(vs['N'])}[k]); places.append((x,k))
    real=list(places); places[:]=[(f'<&{x}>',k) for x,k in real]
    def fields(c,k): x=c.replace('&',''); return [(f'{x}.n','N'),(f'{x}.s','S')] if k=='C' else [(x,'S' if k=='T' else 'N')]
    results=[]
    def do_call(ind=1):
        e,ret=call(ind)
        if not e: return
        if ret: m=name(); L(f'{m} := {e}; _ = {m}',ind); ind==1 and (results.append((m,ret)),vs[ret].append(m))
        else: L(e,ind)
    def danger(ind=1):
        x,t=R.choice(owned); c=R.random()
        if c<.75: L(f'free({x}, a)' if t=='N' else f'delete({x}, a)',ind)
        elif c<.82: L('free_all(a)',ind)
        elif t=='N': L(f'{x}.{ch("next","other")} = {ch("nil",R.choice(vs["N"]))}',ind)
        else: c,k=R.choice(places); y,u=R.choice(fields(c,k)); L(f'{y} = {value(u)}',ind)
    for _ in range(ch(1,1,2)): do_call()
    if R.random()<.35:
        c,k=R.choice(places); v=c.replace('&',''); x,t=R.choice(fields(c,k)); root=v[1:-1]; m=name()
        p.loops.append(ch([],[f'live {root} from {root}'],[f'live {root} from {root}'],[f'live {x.replace(v,root)} from {R.choice(owned)[0]}']))
        L(f'for {m} := 0; {m} < 3; {m} += 1 {{'); do_call(2)
        if R.random()<.6: step(c,k,2)
        if R.random()<.15: danger(2)
        use(x,t,2); L('}')
    for _ in range(ch(0,1,1,1,2)): danger()
    if R.random()<.3: do_call()
    for _ in range(ch(1,1,2)):
        c,k=R.choice(places); use(*R.choice(results+results+fields(c,k)))
    if R.random()<.2: danger(); c,k=R.choice(places); use(*R.choice(results+fields(c,k)))
    return p
def gen_iterators(i):  # variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={'a':'borrows'}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    vs={'N':['n0','n1'],'S':['s0'],'X':['xs']}; cursors=[]
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def use(x,k,ind):
        if k=='N': L(f'if {x} != nil {{ {ch(f"{x}.value += 1",f"_ = strings.clone({x}.name, b)")} }}',ind)
        elif k=='S': L(f'_ = strings.clone({x}, b)',ind)
        else: L(f'if len({x}) > 0 {{ _ = strings.clone({x}[0], b) }}',ind)
    def lose(ind): L(ch('free(n0, a)','free(n1, a)','free(n1, a)','delete(s0, a)','free_all(a)','n0.next = nil','n0.name = ""'),ind)
    def loop(ind):
        p.n+=1; j=p.n; c=f'c{j}'; kind=ch('next','next','text','text','pop','pop','fresh','reset','row','row','peek'); left=ch(2,3)
        t={'text':'string'}.get(kind,'Cursor')
        L(f'<@{c}: {t}><!{c}: {t}>',ind); L(f'<{c}> = '+('s0' if kind=='text' else f'{{n = {ch("n0","n0","n0","n1")}, left = {left}}}'),ind)
        if kind=='peek': L(f'm{j} := n0',ind)
        if kind!='text': cursors.append(c)
        extra=f'0 if '+(f'len(<{c}>) == 4' if kind=='text' else f'<{c}>.left == {left}')+f' else {ch("n0","n1")}.value' if R.random()<.35 else '0'
        call={'next':f'next_node(<&{c}>, {extra})','text':f'next_text(<&{c}>, {extra})','pop':f'pop_node(<&{c}>, a)','fresh':f'fresh_node(<&{c}>, a)','reset':f'reset_node(<&{c}>, a)','row':f'next_row(<&{c}>, xs)','peek':f'peek(m{j}, <&{c}>)'}[kind]
        good={'next':[f'live {c} from n0'],'text':[f'live {c} from s0'],'pop':[f'chain({c}.n, a)'],'fresh':[],'reset':['arena(a)'],'row':[],'peek':[f'live m{j} from n0']}[kind]
        d=R.random(); inv=good if d<.8 else [] if d<.88 else good+[ch('arena(a)','owns n0 from a','owns s0 from a')]
        if '.value' in extra and R.random()<.4: inv=inv+['live n1 from n1']
        p.loops.append(inv); k={'text':'S','peek':'S','row':'X'}.get(kind,'N'); v=f'e{j}'
        if R.random()<.4: lose(ind)
        L(f'l{j}: for {v}{f", i{j}" if kind=="next" and R.random()<.4 else ""} in {ch(call,call,f"({call})")} {{',ind)
        if kind in ('pop','fresh') and R.random()<.7: L(f'{ch("","defer ")}free({v}, a)',ind+1)
        for _ in range(R.randint(1,3)):
            d=R.random()
            if d<.3: use(v,k,ind+1)
            elif d<.4: use(f'last{k}',k,ind+1)
            elif d<.65: L(f'last{k} = {v}',ind+1)
            elif d<.7: L(f'if k == 2 {{ {ch("break","continue")} }}',ind+1)
            elif d<.75: lose(ind+1)
            elif d<.8 and k=='N': L(ch(f'free({v}, a)',f'{v}.next = nil',f'{v}.next = lastN',f'{v}.name = s0'),ind+1)
            elif d<.86 and kind=='peek': L(f'm{j} = m{j}.next',ind+1)
            elif d<.9 and kind!='text': L(ch(f'<{c}>.n = {ch("nil","n0","lastN")}',f'<{c}>.left -= 1'),ind+1)
            elif d<.97 and ind==1: loop(2)
        if R.random()<.12: L(ch('break',f'break l{j}'),ind+1)
        L('}',ind)
    for n in vs['N']: L(f'{n} := new(Node, a)'); L(f'if {n} == nil {{ return }}')
    L('s0 := strings.clone("abcd", a)'); L('if s0 == "" { return }'); L('xs := make_names(a)'); L('lastN: ^Node; lastS := ""; lastX: []string; _, _, _ = lastN, lastS, lastX')
    if R.random()<.08:  # only the call in the header changes the cursor
        L('<@c: Cursor><!c: Cursor>'); L('<c> = {n = n0, left = 2}'); L(ch('free(n1, a)','free(n1, a)','n1.value += 1')); p.loops.append(['live c from n0'])
        L(f'for e in next_node(<&c>, 0 if <c>.left == 2 else {ch("n1","n1","n0")}.value) {{ if e == nil {{ break }} }}'); return p
    if R.random()<.75: L('n0.next = n1')
    if R.random()<.4: L(f'{ch("n0","n0","n1")}.name = s0')
    for _ in range(ch(1,1,2)):
        loop(1)
        for _ in range(ch(0,1,1,2)): lose(1)
        for _ in range(ch(0,1,1)): k=ch('N','S','X'); use(f'last{k}',k,1)
        if cursors and R.random()<.3: L(f'if <{cursors[0]}>.n != nil {{ <{cursors[0]}>.n.value += 1 }}') if p.lines.count(f'\t<@{cursors[0]}: Cursor><!{cursors[0]}: Cursor>') else None
        if R.random()<.5: use(ch('n0','n1'),'N',1)
    return p
def gen_exits(i):  # frees two nodes around early exits, deferred statements depend on the result
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    p.kind='E'; p.fails=ch('(ok: bool)','(ok: bool)','(ok: ^Node)'); is_bool='bool' in p.fails; good,bad=('true','false') if is_bool else ('nil','&failed')
    def L(x,ind): p.lines.append(chr(9)*ind+x)
    def cond(): return f'k {ch("==","!=","<",">")} {R.randrange(5)}'
    def leave(x): return f'({x}) or_return' if is_bool else f'({"nil" if x=="true" else bad if x=="false" else f"nil if {x} else {bad}"}) or_return'
    def simple(): x=ch('x','x','y'); return ch(f'free({x}, a)',f'{x}.value += 1')
    def failed(): return ch('ok','!ok') if is_bool else ch('ok == nil','ok != nil')
    def block(ind,n,label,in_switch):
        for _ in range(n):
            c=R.random()
            if c<.3: L(simple(),ind)
            elif c<.5: L(leave(ch(cond(),cond(),'false')),ind)
            elif c<.6: L(f'ok = {ch(good,bad)}',ind)
            elif c<.68: L(f'if {cond()} {{ {simple()} }}',ind)
            elif c<.74 and ind==1: L(f'defer if {failed()} {{ {simple()} }}',ind)
            elif c<.84 and label: L(f'({cond()}) {ch("or_break","or_continue")}{ch("",f" {label}")}',ind)
            elif ind<3:
                p.n+=1; l=f'l{p.n}'; j=f'i{p.n}'; header=(leave(cond()) if is_bool else '')
                if R.random()<.3 and label:
                    L('switch k {',ind); L('case 0 ..= 3:',ind); block(ind+1,2,label,True); L('}',ind); continue
                p.loops.append([f'owns {x} from a' for x in 'xy' if R.random()<.4])
                if R.random()<.5: L(f'{l}: for {j} := 0; {j} < 2; {j} += 1 {{',ind)
                else: L(f'{l}: for {j} := 0; (exit_value({cond()}) or_return) + {j} < 2; {j} += 1 {{' if is_bool else f'{l}: for {j} in 0 ..< 2 {{',ind)
                block(ind+1,ch(1,2,2),l,False)
                if R.random()<.5: L('break' if R.random()<.5 else f'return {ch(good,bad)}',ind+1)
                L('}',ind)
    for x in 'xy': L(f'{x} := new(Node, a); _ = {x}',1); L(f'if {x} == nil {{ return {good} }}',1)
    if R.random()<.7: L(f'defer if {failed()} {{ {simple()} }}',1)
    block(1,R.randint(2,5),'',False); L(f'return {ch(good,bad)}',1)
    return p
def gen_copies(i):  # `<%l: T>` declares memory for literal `<*l: T{...}>`, `<guard>` is a guard for `a`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    if R.random()<.4: p.arena['a']='borrows'; p.lines=['\tcontext.temp_allocator = a']
    vs={k:[] for k in 'BSXZN'}; owned=[]  # bytes, strings, slices of strings and of nodes, nodes
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def name(k): p.n+=1; return f'{k.lower()}{p.n}'
    def add(k,v,e,ind=1): L(f'{v} := {e}; _ = {v}',ind); ind==1 and vs[k].append(v)
    def pick(k): return R.choice(vs[k][-3:]) if vs[k] else None
    def part(x): return ch(x,x,x,f'{x}[:]',f'{x}[1:]',f'{x}[:1]',f'{x}[:0]')
    def make(k):
        v=name(k); e={'B':'make([]u8, 3, a)','S':'strings.clone("abc", a)','X':'make([]string, 2, a)','Z':'make([]^Node, 2, a)','N':'new(Node, a)'}[k]
        L(f'{v} := {e}'); L(f'if {v} == {chr(34)*2 if k=="S" else "nil"} {{ return }}'); vs[k].append(v); owned.append((v,k))
        if k=='X' and vs['S'] and R.random()<.7: L(f'{v}[0] = {pick("S")}')
        if k=='Z' and vs['N'] and R.random()<.7: L(f'{v}[0] = {pick("N")}')
    def literal(ind,t=''):
        l=name('l'); fs=[f'value = {R.randrange(3)}']
        if vs['N'] and R.random()<.7: fs.append(f'{ch("next","next","other")} = {t or pick("N")}')
        if vs['S'] and R.random()<.4: fs.append(f'name = {pick("S")}')
        R.shuffle(fs); L(f'<%{l}: Node>',ind); return f'<*{l}: Node{{{", ".join(fs)}}}>'
    def convert(ind=1):
        b=pick('B')
        if b: add('S',name('S'),ch('string({})','cast(string){}','transmute(string){}').format(part(b)),ind)
    def copying():
        k=ch('B','B','X','X','Z','Z'); d,s=pick(k),pick(ch('B','S') if k=='B' else k)
        if d and s: return f'copy({part(d)}, {part(s)})'
    def lose(ind=1):
        c=R.random()
        if c<.12 and p.arena: L('free_all(a)',ind); return
        v,k=R.choice(owned)
        if ind==1 and R.random()<.7: owned.remove((v,k)); v in vs[k] and R.random()<.8 and vs[k].remove(v)
        if k=='B' and R.random()<.3: v=f'string({v})'
        L(f'free({v}, a)' if k=='N' else f'delete({v}, a)',ind)
    def use(ind=1,k=None,x=None):
        k=k or ch('B','S','S','X','X','Z','Z','N','N'); x=x or pick(k)
        if not x: return
        if k=='B': L(f'if len({x}) > 0 {{ {x}[0] = 1 }}',ind)
        elif k=='S': L(f'_ = strings.clone({x}, b)',ind)
        elif k=='X': L(f'if len({x}) > 0 {{ _ = strings.clone({x}[0], b) }}',ind)
        elif k=='Z': L(f'use_N({x}[0])' if R.random()<.4 else f'if m := {x}[0]; m != nil {{ m.value += 1 }}',ind)
        else: L(ch(f'if {x} != nil {{ {x}.value += 1 }}',f'use_N({x})',f'if m := {x}.next; m != nil {{ m.value += 1 }}',f'_ = strings.clone({x}.name, b)'),ind)
    for k in R.sample('BBSSXXZZNN',ch(2,3,4)): make(k)
    for _ in range(R.randint(2,5)):
        c=R.random(); e=copying()
        if c<.28 and e: L(ch('',"_ = ")+e)
        elif c<.36 and e and owned:  # the count decides
            v=name('c'); L(f'{v} := {e}'); x,k=R.choice(owned); L(f'if {v} {ch("==","!=",">","<")} {R.randrange(4)} {{ {"free" if k=="N" else "delete"}({x}, a) }}'); L(f'if {v} {ch("==","!=",">","<")} {R.randrange(4)} {{'); use(2); L('}')
        elif c<.41 and p.arena=={}:  # the pointer is copied, then its node is freed
            n,z,d=name('N'),name('Z'),name('Z'); L(f'{n} := new(Node, a)'); L(f'if {n} == nil {{ return }}'); L(f'{z}: [2]^Node; {d}: [3]^Node'); L(f'{z}[0] = {n}'); L(f'copy({part(d+"[:]")}, {z}[:])'); R.random()<.7 and L(f'free({n}, a)'); use(1,'Z',d)
        elif c<.5: convert()
        elif c<.64: e=literal(1); v=name('N'); add('N',v,e); R.random()<.25 and L(f'own_N({v})')
        elif c<.74:  # the literal ends with the block, or it's the same one in each iteration
            v=name('N'); L(f'{v}: ^Node; _ = {v}'); is_loop=R.random()<.5; vs['N'].append(v)
            if is_loop: p.loops.append(ch([],[],[f'{v} == nil or owns {v}'],[f'live {v} from {R.choice(owned)[0]}'] if owned else [])); L('for _ in 0 ..< 3 {')
            else: L(ch('{','if k > 1 {'))
            if is_loop and R.random()<.3: use(2)
            e=literal(2,v if R.random()<.3 else ''); L(f'{v} = {e}',2)
            if R.random()<.4: L(f'{v}.value += 1',2)
            L('}')
        elif c<.82 and len(vs['B'])>1:  # the index replaces the slice
            x,y=R.sample(vs['B'],2); v=name('S'); old=name('B'); add('B',old,x); q=ch('string({})[{}:]','(cast(string){})[{}:]','string({}[:])[{}:]','string({})[:][{}:]'); add('S',v,q.format(x,f'swap_B(&{x}, {y})')); R.random()<.6 and L(f'delete({ch(old,y)}, a)'); use(1,'S',v)
        elif c<.9 and p.arena:
            v=name('S'); L(f'{v} := "x"; _ = {v}'); vs['S'].append(v); L(ch('{','if k > 1 {','for _ in 0 ..< 2 {')); 'for' in p.lines[-1] and p.loops.append(ch(['arena(a)'],['arena(a)'],[]))
            L('<guard>',2); L(f'{v} = strings.clone("abc", {ch("a","a","b")})',2); use(2); L('}')
        elif owned: lose()
        if owned and R.random()<.2:
            lose(); e=copying()
            if e and R.random()<.4: L(e)
        if R.random()<.6: use()
    for _ in range(ch(1,2)): use()
    return p
def gen_aliases(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='D'
    nodes=[]; numbers=[]; slices=[]; rows=[]; arrays=[]; places=[]; sure=[]  # expressions, `places` are nodes whose pointers can be changed
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def node(): return R.choice(nodes+['nil']) if R.random()<.95 else 'nil'
    def number(): return R.choice(numbers+[f'&{x[1:] if x[0]=="&" else x}.value' for x in sure])
    def bounds(): return ch(':',':2','2:','1:',':1',':3','k % 2:','1:2',':k % 3')
    def numbers_(): return f'{R.choice(slices)}[{bounds()}]' if slices and R.random()<.9 else ch('nil','{}')
    def nodes_(): return f'{R.choice(rows)}[{bounds()}]' if rows and R.random()<.8 else 'nil'
    def call(ind=1):
        qs=[q for q in procs if q.params][-20:]
        if qs and R.random()<.3:
            q=R.choice(qs); p.calls.add(q.i); args=[node() if t=='N' else number() if t=='i' else numbers_() for _,t in q.params]
            L(f'f{q.i}({", ".join(args+["k","a","b"])})',ind); return
        c=ch('node','node','number','number','numbers','nodes','both','listed','dynamic','found','found')
        args={'node':lambda:[node(),node(),nodes_()],'number':lambda:[node(),number(),numbers_(),number()],'numbers':lambda:[numbers_(),numbers_(),number(),node()],'nodes':lambda:[nodes_(),node(),number()],
              'both':lambda:[node(),node(),node()],'listed':lambda:[node(),'{'+', '.join(node() for _ in range(R.randrange(3)))+'}'],'dynamic':lambda:[R.choice(arrays+['nil']),numbers_()],'found':lambda:[R.choice(sure),R.choice(sure)]}[c]()
        L(f'set_{c}({", ".join(args)})',ind)
    def link(ind=1):  # a new pointer, or the old one is removed
        if places: L(f'{R.choice(places)}.{ch("next","other")} = {ch(node(),node(),"nil")}',ind)
    kind=ch('driver','driver','owner','owner','row','live'); invariant=[]
    if kind!='driver':
        flag=ch('#no_alias ','#no_alias ',''); p.params=[(flag+'n0','N')]; nodes.append('n0')
        if kind=='owner':
            sure.append('n0'); places.append('n0'); p.bor.append('owns n0')
            for f in ('next','other'):
                c=R.random()
                if c<.5: p.req.append(f'live n0.{f}'); 
                elif c<.7: p.req.append(f'n0.{f} == nil')
            p.req+=['n0.name == ""','n0.names == nil']; R.random()<.5 and p.ens.append('n0.next == old(n0.next) and n0.other == old(n0.other) and n0.name == "" and n0.names == nil')
        elif kind=='row': p.req.append('row(n0, a)')
        if kind=='owner' and R.random()<.5: p.params.append(('n1','N')); nodes.append('n1'); R.random()<.4 and p.bor.append('owns n1') and sure.append('n1')
        if R.random()<.4: p.params.append((ch('#no_alias ','')+'xs','I')); slices.append('xs'); R.random()<.6 and p.bor.append('owns xs')
        if R.random()<.3: p.params.append(('p','i')); numbers.append('p')
    for _ in range(ch(1,2,2,3)):
        v=f'v{p.n}'; p.n+=1; c=R.random()
        if c<.5: L(f'{v}: Node'); nodes.append('&'+v); sure.append('&'+v); places.append(v)
        elif c<.62: L(f'{v} := new(Node, a); if {v} == nil {{ return }}'); nodes.append(v); sure.append(v); places.append(v)
        elif c<.78: L(f'{v}: [4]int'); slices.append(v); numbers+=[f'&{v}[0]',f'&{v}[2]',f'&{v}[k % 2]']
        elif c<.9: L(f'{v}: [3]Node'); rows.append(v); nodes+=[f'&{v}[0]',f'&{v}[2]']; places+=[f'{v}[0]',f'{v}[1]',f'{v}[2]']
        else: L(f'{v} := make([dynamic]int, 4, a)'); arrays.append(v); slices.append(v)
    if not sure: L('z: Node'); nodes.append('&z'); sure.append('&z'); places.append('z')
    if not numbers: L('x, y: int; _, _ = x, y'); numbers+=['&x','&y']
    for _ in range(R.randint(2,7)):
        c=R.random()
        if c<.4: link()
        elif c<.9: call()
        elif c<.95: L(f'if k > {ch(1,3)} {{'); link(2); R.random()<.5 and call(2); L('}')
        else: p.loops.append([b for b in p.bor if R.random()<.8]); L('for _ in 0 ..< 2 {'); R.random()<.5 and link(2); call(2); L('}')
    for v in [x[1:] if x[0]=='&' else x for x in sure]+slices+rows+arrays: L(f'_ = {v}')
    return p
def gen_booleans(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def pool(role): return [q for q in procs if getattr(q,'role',None)==role][-12:]
    def cond(f): return ch(f,f,f'!{f}')
    def maybe(x,rate=.75): return x if R.random()<rate else ch('','!')+x.strip('!')
    c=R.random(); p.role=ch('choose','take','keep') if c<.45 or i<NP else 'use'; x=ch('f','!f'); no='f' if x=='!f' else '!f'
    if p.role=='choose':  # one part of the contract holds when `f` does, the other one when it doesn't
        p.params=[('q','N'),('f','b')]; p.ret='R'; good=f'q, {ch("true","q != nil")}'
        L(f'if {maybe(x)} {{ return {good} }}'); L('m := new(Node, a)'); L(ch('return m, m != nil','return m, m != nil','return m, true','return q, false'))
        p.ens=R.sample([f'{no} or live n from q',f'{x} or n == nil or owns n from a',f'{x} or !ok or owns n from a','!ok or n != nil','ok or n == nil',f'{no} or !ok or live n from q'],ch(2,3,3)); return p
    if p.role in ('take','keep'):  # `keep` returns whether the caller still owns the node
        p.params=[('n','N'),('f','b')]; p.req=[ch(f'{no} or owns n from a',f'{no} or owns n from a','owns n from a',f'{no} or n == nil or owns n from a')]
        if p.role=='keep':
            p.ret='b'; g=ch('return','!return'); p.ens=[f'{"return" if g=="!return" else "!return"} or owns n from a']; p.keeps=g
            L(f'if {maybe(x)} {{ {ch("n.value += 1; ","")}return {ch("true","false")} }}'); L(ch('free(n, a)','','if k > 1 { free(n, a) }') or '_ = n'); L(f'return {ch("true","false",x)}'); return p
        if R.random()<.3: p.ens=[ch(f'{no} or owns n from a',f'{x} or owns n from a')]
        for _ in range(ch(1,1,2)): L(f'if {maybe(x)} {{ {ch("free(n, a)","free(n, a)","n.value += 1")} }}')
        return p
    nodes=[]; flags=[]
    def use(ind=1):
        if nodes: n=R.choice(nodes); body=ch(f'if {n} != nil {{ {n}.value += 1 }}',f'free({n}, a)',f'free({n}, a)'); L(f'if {cond(R.choice(flags))} {{ {body} }}' if R.random()<.8 else body,ind)
    L(f'g := k {ch("<",">")} {ch(1,2,3)}; _ = g'); flags.append('g')
    for j in range(ch(1,2)): L(f'n{j} := new(Node, a)'); L(f'if n{j} == nil {{ return }}'); nodes.append(f'n{j}')
    for _ in range(R.randint(1,3)):
        c=R.random(); f=R.choice(flags); arg=ch(f,f,f'!{f}','true','false'); p.n+=1; m,o=f'm{p.n}',f'o{p.n}'
        if c<.35 and pool('choose'):
            q=R.choice(pool('choose')); p.calls.add(q.i); L(f'{m}, {o} := f{q.i}({R.choice(nodes)}, {arg}, k, a, b); _, _ = {m}, {o}'); nodes.append(m); flags.append(o)
        elif c<.5 and pool('take'): q=R.choice(pool('take')); p.calls.add(q.i); L(f'f{q.i}({R.choice(nodes)}, {arg}, k, a, b)')
        elif c<.65 and pool('keep'): q=R.choice(pool('keep')); p.calls.add(q.i); L(f'{o} := f{q.i}({R.choice(nodes)}, {arg}, k, a, b); _ = {o}'); flags.append(o)
        elif c<.85:  # the flag says whether the node was already freed
            n=R.choice(nodes)
            if R.random()<.7: n=f'n{p.n}n'; L(f'{n} := new(Node, a)'); L(f'if {n} == nil {{ return }}'); nodes.append(n)
            L(f'{o} := false; _ = {o}'); flags.append(o)
            p.loops.append(ch([f'{o} or owns {n} from a'],[f'{o} or owns {n} from a'],[f'!{o} or owns {n} from a'],[f'!{o}',f'owns {n} from a']))
            L(f'for i{p.n} in 0 ..< 3 {{'); L(f'if {maybe("!"+o)}{ch(f" && i{p.n} == k",f" && {n}.value == i{p.n}","")} {{ free({n}, a); {o} = {ch("true","true","true","false")} }}',2)
            if R.random()<.4: L(f'if {o} {{ break }}',2)
            if R.random()<.3: use(2)
            L('}')
            if R.random()<.5: L(f'if {maybe("!"+o)} {{ free({n}, a) }}')
        if R.random()<.6: use()
    use(); return p
def gen_elements(i):  # variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def pool(role,k): return [q for q in procs if getattr(q,'role',None)==role and q.elem==k][-8:]
    def claim(k,source=True):  # what holds for an element `x`
        fs=lambda t: ch(f'live x{t} from {ch("n","m") if t==".next" or k=="Z" else ch("s","t")}' if source else f'live x{t}',f'live x{t} from {ch(*"stnm")}' if source else f'live x{t}',f'live x{t}',f'x{t} in a',f'x{t} in a',f'x{t} in b')
        if k!='W': return fs('')
        return ch(fs('.name'),fs('.next'),f'({fs(".name")} and {fs(".next")})',f'({fs(".name")} and {fs(".next")})',ch('live x from n','live x from s') if source else 'live x')
    def each(v,c): return f'each x in {v}: {c}'
    def store(xs,k,ss,ns,ind=1,j=None):
        j=j or ch('0','1','k'); s_=R.choice(ss+ss+['"lit"','strings.clone("cc", a)']) if ss else '"lit"'; n_=R.choice(ns+ns+['nil','new(Node, a)']) if ns else ch('nil','new(Node, a)')
        if k=='X': L(f'{xs}[{j}] = {s_}',ind)
        elif k=='Z': L(f'{xs}[{j}] = {n_}',ind)
        else: L(ch(f'{xs}[{j}].name = {s_}',f'{xs}[{j}].next = {n_}',f'{xs}[{j}] = {{name = {s_}, next = {n_}}}'),ind)
    def use(e,k,ind=1):
        if k=='W' and R.random()<.3: v=new('w'); L(f'{v} := {e}; _ = {v}',ind); e=v
        L({'X':f'_ = strings.clone({e}, b)','Z':f'if r := {e}; r != nil {{ r.value += 1 }}','W':ch(f'_ = strings.clone({e}.name, b)',f'if r := {e}.next; r != nil {{ r.value += 1 }}')}[k],ind)
    k=ch('X','X','Z','W'); p.elem=k; c=R.random(); p.role='make' if c<.3 or i<NP else 'change' if c<.5 else 'array' if c<.6 else 'use'
    if p.role=='make':
        p.params=[('s','S'),('t','S'),('n','N'),('m','N')]; p.ret=k; p.claim=claim(k); is_each=R.random()<.9
        if R.random()<.35: x=ch(*'stnm'); p.req.append(f'{x} in a'); p.claim=p.claim.replace(f' from {x}','')
        if R.random()<.2: p.arena['a']='borrows'
        p.ens=[f'return == nil or (owns return from a and {each("return",p.claim)})']; L(f'xs := make({TY[k]}, {ch(1,2,3)}, a)'); L('if len(xs) < 2 { return xs }')
        if R.random()<.5:
            p.loops=[[f'owns xs from a'+(f' and {each("xs",ch(p.claim,p.claim,"live x"))}' if is_each else '')]]; L(f'for i in 0 ..< {ch("2","len(xs)")} {{'); store('xs',k,ch(['s','s[1:]'],['s'],['t'],['s','t']),ch(['n'],['m'],['n','m']),2,'i'); R.random()<.4 and use('xs[0]',k,2); L('}')
        for j in range(ch(0,1,2,2)): store('xs',k,ch(['s'],['t']),ch(['n'],['m']),1,ch('0','1',str(j)))
        if p.arena and R.random()<.6: L('free_all(a)')
        L('return xs'); return p
    if p.role=='change':
        p.params=[('xs',k),('s','S'),('t','S'),('n','N'),('m','N')]; p.claim=claim(k,False); own=ch('owns xs','owns xs','owns xs from a'); whole=f'{own} and {each("xs",p.claim)}'
        if R.random()<.75: p.bor=[whole]
        else: p.bor=[own]; p.req=[each("xs",p.claim)] if R.random()<.5 else []
        if R.random()<.3 and p.bor==[whole]: p.ret={'X':'S','Z':'N','W':'S'}[k]; p.ens=[ch('live return','live return','live return from s','return in a')]
        if p.ret=='N' and p.ens==['live return from s']: p.ens=['live return from n']
        if R.random()<.15: p.arena['a']='borrows'
        L(f'if len(xs) < 2 {{ return{"" if not p.ret else " nil" if p.ret=="N" else chr(32)+chr(34)*2} }}')
        for _ in range(ch(1,1,2)):
            c=R.random()
            if c<.35: L('xs[0], xs[1] = xs[1], xs[0]')
            elif c<.6: store('xs',k,ch(['s'],['t']),ch(['n'],['m']))
            elif c<.8: p.loops.append(ch([whole],[whole],[own])); L('for i in 0 ..< len(xs) - 1 {'); L(ch('xs[i] = xs[i + 1]','xs[i], xs[i + 1] = xs[i + 1], xs[i]'),2); R.random()<.4 and use('xs[i]',k,2); L('}')
            elif c<.86 and p.arena: L('free_all(a)')
            else: use('xs[0]',k)
        if p.ret: L('return '+(ch('xs[0]','xs[1]','s' if k=='X' else 'n') if k!='W' else ch('xs[0].name','s')))
        return p
    if p.role=='array':  # by value or in the memory of the caller
        t={'X':'E','Z':'F','W':'G'}[k]; is_pointer=k!='W' and R.random()<.6; p.elem=k+('p' if is_pointer else 'v'); c=claim(k,False)
        if is_pointer: p.params=[('xs',{'X':'M','Z':'L'}[k]),('s','S'),('t','S'),('n','N'),('m','N')]; p.bor=[f'owns xs and {each("xs^",c)}'] if R.random()<.8 else ['owns xs']; store('xs',k,ch(['s'],['t']),ch(['n'],['m']),1,ch('0','1')); R.random()<.5 and use('xs[1]',k)
        else:
            p.params=[('xs',t),('s','S'),('t','S'),('n','N'),('m','N')]; p.req=[each('xs',ch('x in a','x in b') if k!='W' else ch('x.name in a','x.next in a'))] if R.random()<.7 else []; use('xs[1]',k)
            if k!='W': p.ret='S' if k=='X' else 'N'; p.ens=[ch('return in a','return in a' if p.req else 'live return from xs','live return')]; L('return xs[0]')
        return p
    if R.random()<.5: p.arena['a']='borrows'
    ss=[]; ns=[]; xss=[]; borrowed=[]; deps={}  # which memory slices and results may need
    def memory():
        if R.random()<.6: v=new('s'); L(f'{v} := strings.clone("abc", {ch("a","a","a","b")})'); L(f'if {v} == "" {{ return }}'); ss.append(v)
        else: v=new('n'); L(f'{v} := new(Node, {ch("a","a","a","b")})'); L(f'if {v} == nil {{ return }}'); ns.append(v)
    if R.random()<.5:  # elements from two sources, one of them is lost
        k=ch('X','X','Z','W'); z=k=='Z' or k=='W' and R.random()<.5; l=ns if z else ss; v='xs'; q=pool('make',k)
        for j in '12': n=('n' if z else 's')+j; L(f'{n} := '+('new(Node, a)' if z else 'strings.clone("abc", a)')); L(f'if {n} == {"nil" if z else chr(34)*2} {{ return }}'); l.append(n)
        def full(e): return (f'"", "", {e[0]}, {e[1]}' if z else f'{e[0]}, {e[1]}, nil, nil')+', k, a, b'
        one=R.sample(l,2)
        if q and R.random()<.7: q=R.choice(q); p.calls.add(q.i); L(f'xs := f{q.i}({full(one)})'); L('if len(xs) < 2 { return }')
        else:
            L(f'<@xs: [2]{TY[k][2:]}><!xs: [2]{TY[k][2:]}>') if R.random()<.5 else L(f'xs := make({TY[k]}, 2, a); if xs == nil {{ return }}'); v='<xs>' if '<' in p.lines[-1] else 'xs'
            for j,x in enumerate(one): L(f'{v}[{j}]{(".next" if z else ".name") if k=="W" else ""} = {x}')
        q=pool('change',k) if v=='xs' else pool('array',k+'p')
        if q and R.random()<.5:
            q=R.choice(q); p.calls.add(q.i); r=ch('_','r'); L((f'{r} {":=" if r=="r" else "="} ' if q.ret else '')+f'f{q.i}({"xs" if v=="xs" else "<&xs>"}, {full(R.sample(l,2))})')
            if q.ret and r=='r': L('_ = r'); borrowed.append(('r','X' if q.ret=='S' else 'Z'))
        e=f'{v}[{ch(0,1)}]'
        if R.random()<.6: L(f'e := {e}; _ = e'); e='e'
        if R.random()<.2: L('free_all(a)') if p.arena else L('delete(xs, a)') if v=='xs' else None
        else: L(f'{"free" if z else "delete"}({R.choice(l)}, a)')
        if borrowed and R.random()<.5: use(*borrowed[0])
        if k=='W' and R.random()<.8: L(f'if r := {e}.next; r != nil {{ r.value += 1 }}' if z else f'_ = strings.clone({e}.name, b)')
        else: use(e,k)
        return p
    for _ in range(ch(2,3)): memory()
    def args(): x=[R.choice(l[-2:]) if l else e for l,e in ((ss,'""'),(ss,'""'),(ns,'nil'),(ns,'nil'))]; return ', '.join(x+['k','a','b']),set(x)
    def put(v,k,ind=1): store(v,k,ss,ns,ind,ch('0','1')); deps[v]|={x for x in ss+ns if re.search(rf'\b{x}\b',p.lines[-1])}
    def make():
        k=ch('X','X','Z','W'); v=new('xs'); q=pool('make',k)
        if R.random()<.25:
            L(f'<@{v}: [2]{TY[k][2:]}><!{v}: [2]{TY[k][2:]}>'); v=f'<{v}>'; deps[v]=set(); put(v,k); xss.append((v,k,True,None)); return
        deps[v]=set()
        if q and R.random()<.8: q=R.choice(q); p.calls.add(q.i); x,deps[v]=args(); L(f'{v} := f{q.i}({x})')
        else: q=None; L(f'{v} := make({TY[k]}, 2, a)')
        L(f'if len({v}) < 2 {{ return }}'); xss.append((v,k,False,q and q.claim))
        if not q or R.random()<.2: put(v,k)
    def lose(ind=1):
        c=R.random(); x=None
        if c<.45 and ss: x=R.choice(ss); L(f'delete({x}, a)',ind)
        elif c<.7 and ns: x=R.choice(ns); L(f'free({x}, a)',ind)
        elif c<.77 and p.arena: L('free_all(a)',ind)
        elif c<.9:
            v=[x[0] for x in xss if not x[2]]
            if v: x=R.choice(v); L(f'delete({x}, a)',ind)
        elif len(ns)>1: L(f'{ns[0]}.next = {ns[1]}',ind)
        if x and ind==1:  # usually it isn't used again
            for l in (ss,ns): x in l and R.random()<.95 and l.remove(x)
            if R.random()<.8: xss[:]=[y for y in xss if y[0]!=x and x not in deps[y[0]]]; borrowed[:]=[y for y in borrowed if x not in deps[y[0]]]
    def using(ind=1):
        if borrowed and R.random()<.35: use(*R.choice(borrowed),ind)
        elif xss: v,k,_,_=R.choice(xss); use(f'{v}[{ch(0,1)}]',k,ind)
    make()
    for _ in range(R.randint(2,4)):
        c=R.random()
        if c<.12 or not xss: make(); continue
        v,k,is_array,c_=R.choice(xss)
        if c<.3: e=new('e'); L(f'{e} := {v}[{ch(0,1)}]; _ = {e}'); borrowed.append((e,k)); deps[e]=set(deps[v])
        elif c<.6:
            q=[x for x in (pool('change',k) if not is_array else pool('array',k+'v')+pool('array',k+'p'))]
            if q:
                q=R.choice(q); p.calls.add(q.i); x=f'<&{v[1:-1]}>' if q.elem.endswith('p') else v; y,d=args(); e=f'f{q.i}({x}, {y})'; deps[v]|=d
                if q.ret: r=new('e'); L(f'{r} := {e}; _ = {r}'); borrowed.append((r,'X' if q.ret=='S' else 'Z')); deps[r]=set(deps[v])
                else: L(e)
        elif c<.75:
            w=v.strip('<>'); inv=ch([f'live {w} from {w}'],[f'owns {w} from a and '+each(w,c_ if c_ and 'from' not in c_ else claim(k,False))]) if not is_array else ch([],[each(w,claim(k,False))],[f'live {w} from {w}'])
            if p.arena and R.random()<.4: inv=inv+['arena(a)']
            p.loops.append(inv); L('for _ in 0 ..< 2 {'); 'owns' in str(inv)+v and R.random()<.5 and put(v,k,2); R.random()<.1 and lose(2); use(f'{v}[0]',k,2); L('}')
        else: put(v,k)
        if R.random()<.35: lose()
        if R.random()<.5: using()
    lose(); using(); R.random()<.5 and using(); return p
def gen_dynamic(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def pool(role,k=None): return [q for q in procs if getattr(q,'role',None)==role and (not k or q.elem==k)][-10:]
    def element(k): return {'1':'k','4':"'c'",'2':ch('"lit"',*(ss or ['"lit"'])),'3':ch('nil',*(ns or ['nil']))}[k]
    def grow(x,k,ind=1):  # `x` is a place like `xs` or `s.names`, or a pointer like `*xs`
        q=x[1:] if x[0]=='*' else f'&{x}'; v=f'{x[1:]}^' if x[0]=='*' else x; c=R.random(); e=element(k)
        if R.random()<.45: return change_more(q,v,k,ind)
        if c<.45: L(ch(f'append({q}, {e})',f'append({q}, {e})',f'append({q}, {e}, {element(k)})',f'_, _ = append({q}, {e})'),ind)
        elif c<.55: L(f'append({q}, ..{v}[{ch("","1") if R.random()<.2 else ""}:])',ind)
        elif c<.6 and k=='4': L(f'append({q}, {ch(*(ss or [chr(34)*2]))})',ind)
        elif c<.6: L(f'if len({v}) > 0 {{ append({q}, {v}[0]) }}',ind)
        elif c<.72: L(f'reserve({q}, {ch(1,4,20)})',ind)
        elif c<.84: L(f'resize({q}, {ch(0,1,4,20)})',ind)
        elif c<.92: L(f'if len({v}) > 0 {{ {ch("","_ = ")}pop({q}) }}',ind)
        else: L(f'clear({q})',ind)
    def change_more(q,v,k,ind):  # `q` is a pointer to the array `v`
        c=R.random(); e=element(k); n=ch('','_, _ = '); part=ch(f'{v}[:]',f'{v}[1:]',f'{v}[:0]') if k!='4' or R.random()<.5 else f'string({v}[:])'; spread='' if part.startswith('string(') else '..'
        if c<.16: L(ch(f'inject_at({q}, {ch(0,0,1,6)}, {e})',f'{n}inject_at({q}, 0, {e}, {element(k)})',f'inject_at({q}, len({v}), {e})'),ind)
        elif c<.28: L(ch(f'assign_at({q}, {ch(0,1,7,-1,"k")}, {e})',f'{n}assign_at({q}, {ch(0,3,-1)}, {e}, {element(k)})'),ind)
        elif c<.33: L(f'if len({v}) > 1 {{ {ch("inject_at","assign_at")}({q}, {ch(0,1)}, {spread}{part}) }}',ind)
        elif c<.38 and k=='4': L(f'{ch("inject_at","assign_at")}({q}, {ch(0,2)}, {ch(*(ss or [chr(34)*2]))})',ind)
        elif c<.43: L(f'append_nothing({q})',ind)
        elif c<.56: L(f'{n}shrink({q}{ch("","",", 0",", 1",", 9")})',ind)
        elif c<.76: L(f'if len({v}) > {ch(0,0,1)} {{ {ch(f"ordered_remove({q}, 0)",f"unordered_remove({q}, 0)",f"ordered_remove({q}, len({v}) - 1)",f"remove_range({q}, 0, 1)",f"_ = pop_front({q})")} }}',ind)
        elif c<.88: L(f'_, _ = {ch("pop_safe","pop_front_safe")}({q})',ind)
        elif c<.92 and k in '14': L(f'non_zero_resize({q}, {ch(1,5)})',ind)
        elif c<.95: L(f'non_zero_reserve({q}, {ch(1,20)})',ind)
        else: L(f'non_zero_append({q}, {e})',ind)
    def use(x,k,ind=1):  # an element with the value `x`
        if k in '14': L(f'_ = {x}',ind)
        elif k=='2': L(f'_ = strings.clone({x}, b)',ind)
        else: v=new('r'); L(f'if {v} := {x}; {v} != nil {{ {v}.value += 1 }}',ind)
    def claim(k,ps): return ch(*[f'live x from {n}' for n in ps],'live x','live x','x in a') if k in '23' else None
    def owns(v,k,al,c=None): return f'owns {v}'+(f' from {al}' if al else '')+(f' and each x in {v}: {c}' if c else '')
    ss=[]; ns=[]; k=ch('1','2','2','3','3','4'); p.elem=k; c=R.random(); T=TY[k]; al=ch('a','a','a','b','context.allocator','context.allocator',None)
    p.role='make' if c<.2 or i<NP and c<.6 else 'grow' if c<.4 or i<NP else 'store' if c<.5 else 'take' if c<.55 else 'read' if c<.65 else 'use'
    if p.role!='use' and R.random()<.12: L(f'context.allocator = {ch("a","b")}')
    if p.role in ('make','grow') and k in '23' and R.random()<.6:
        p.params=[('s','S')] if k=='2' else [('n','N')]; (ss if k=='2' else ns).append(p.params[0][0]); 
        if R.random()<.3: p.req.append(p.params[0][0]+' in a')
    if p.role=='make':
        if p.req: ps=[]
        else: ps=ss+ns
        p.ret=k; p.alloc=al; cl=claim(k,ps) if R.random()<.7 else None; p.claim=cl; e=R.random()
        if e<.2: p.ens=['return in a']; p.alloc='arena'
        else: p.ens=[owns('return',k,al,cl)]
        x=al or ch('a','b'); 
        if R.random()<.12: x=ch('a','b','context.allocator')
        L(f'xs: {T}' if R.random()<.35 and x=='context.allocator' else f'xs := make({T}, {ch("",f"{ch(0,1,3)}, ","0, 4, ")}{x})')
        if R.random()<.15: p.arena['a']='borrows'
        for _ in range(ch(0,1,1,2)):
            if R.random()<.6: grow('xs',k)
            else: p.loops.append([owns('xs',k,x if R.random()<.9 else None,cl)] if R.random()<.92 else []); L(f'for i in 0 ..< {ch("k","2","12")} {{'); grow('xs',k,2); L('}')
        if p.arena and R.random()<.5: L('free_all(a)')
        L('return xs'); return p
    if p.role=='grow':
        p.params=[('xs',str(int(k)+4))]+p.params; p.alloc=al; cl=claim(k,[]) if R.random()<.6 else None; p.claim=cl; whole=f'owns xs and {owns("xs^",k,al,cl)}'
        if cl and R.random()<.8: p.req=[whole]+p.req; p.ens=[whole]
        else: p.bor=[whole] if R.random()<.9 else [f'xs == nil or ({whole})']
        if R.random()<.1: p.arena['a']='borrows'
        for _ in range(ch(1,1,2)):
            c=R.random()
            if c<.55: grow('*xs',k)
            elif c<.65: L(f'ys := xs^; append(xs, {element(k)}); xs^ = {ch("ys","xs^","ys")}'.replace('ys','ys'+str(_)))
            elif c<.75: L(f'if len(xs) > 0 {{'); L('p := &xs[0]',2); grow('*xs',k,2); L(ch('p^ = {}','p = &xs[0]' if R.random()<.3 else 'p^ = {}'),2); L('}')
            elif c<.8 and p.arena: L('free_all(a)')
            elif c<.88: L(ch(f'delete(xs^); xs^ = {{}}','delete(xs^)',f'delete(xs^); xs^ = make({T}, {al or "a"})'))
            else: p.loops.append([whole] if R.random()<.9 else []); L(ch('for i in 0 ..< 3 {','for x, i in xs^ {\n\t\t_ = x\n\t\tif i > 5 { break }')); grow('*xs',k,2); L('}')
        return p
    if p.role=='store':
        p.params=[('st0','K'),('s','S'),('n','N')]; ss.append('s'); ns.append('n'); al=al or 'a'; p.alloc=al; c=R.random()
        if c<.4: p.bor=[f'owns st0 and st(st0^, {al})']
        else:
            w=[f'owns st0 and {owns("st0.names","2",al,ch(None,"live x"))} and {owns("st0.nodes","3",al,ch(None,"live x"))}']; p.req=w; p.ens=w
        for _ in range(ch(1,2,3)):
            f,k=ch(('names','2'),('nodes','3')); c=R.random()
            if c<.6: grow(f'st0.{f}',k)
            elif c<.75: L(f'if len(st0.{f}) > 0 {{'); L(f'p := &st0.{f}[0]',2); grow('st0.'+ch(f,'names','nodes'),'2' if 'names' in p.lines[-1] else '3',2) if False else L(f'append(&st0.{ch("names, s","nodes, n")})',2); L('p^ = {}',2); L('}')
            elif c<.85: L(ch(f'delete(st0.{f}); st0.{f} = {{}}',f'delete(st0.{f}); st0.{f} = make({TY[k]}, {al})',f'delete(st0.{f})'))
            else: p.loops.append(p.bor+p.req); L(f'for x in st0.{f} {{'); L(f'if len(st0.{f}) > 9 {{ break }}',2); L(f'append(&st0.{f}, x)',2); L('}')
        return p
    if p.role=='take':
        p.params=[('xs',k)]; p.alloc=al; p.req=[owns('xs',k,al)]; c=R.random()
        if c<.6: L('delete(xs)')
        else: L('ys := xs'); grow('ys',k); L(ch('delete(ys)','delete(ys)','delete(xs)'))
        return p
    if p.role=='read':  # a part, an element or its address
        is_pointer=R.random()<.4; p.params=[('xs',str(int(k)+4) if is_pointer else k)]; p.elem=k+('p' if is_pointer else ''); w=R.random(); p.ens=[ch('live return from xs','live return')]
        if R.random()<.2: p.req=['xs in a']; p.ens=['return in a']; 
        if k=='2' and w<.6: p.ret='S'; L(f'if len(xs) == 0 {{ return "" }}'); L('return xs[len(xs) - 1]')
        elif k=='3' and w<.6: p.ret='N'; L('if len(xs) == 0 { return nil }'); L('return xs[0]')
        elif k=='4' and w<.6: p.ret='S'; L('return string(xs[:])')
        elif k=='1': p.ret='i'; L('if len(xs) == 0 { return nil }'); L('return &xs[0]')
        elif k=='2': p.ret='X'; L('return xs[:]')
        else: p.ens=[]; L('for x in xs { _ = x }' if not is_pointer else 'for x in xs^ { _ = x }'); R.random()<.3 and L(ch('ys := xs; append(&ys, xs[0])' if not is_pointer else 'clear(xs)','if len(xs) > 0 { xs[0] = {} }'))
        return p
    if R.random()<.12:  # `n` is freed twice when the condition holds, so it's accepted only when the verifier thinks that it can't
        L(f'context.allocator = {ch("a","b")}'); L('n := new(Node, b)'); L('if n == nil { return }'); L(ch('xs: [dynamic]int','xs := make([dynamic]int, 3, a)','xs := [dynamic]int{1, 2}')); L('p: ^[dynamic]int'); L('_, _ = xs, p')
        L(f'if len(xs) == {ch(0,2,3)} {{'); L(ch(f'shrink(&xs{ch("",", 0",", 1",", -1")})','remove_range(&xs, 0, 0)','_, _ = pop_safe(&xs)',f'inject_at(&xs, {ch(0,2,9)}, 1)',f'assign_at(&xs, {ch(0,2,9,-1)}, 1)','append_nothing(&xs)',f'assign_at(p, {ch(-1,"-k - 1")}, 1)','assign_at(p, 0, ..xs[:0])','inject_at(p, 0, 1)','shrink(p)'),2)
        L(f'if {ch("xs == nil","p == nil","len(xs) == 0","len(xs) < 3","len(xs) > 2","cap(xs) < len(xs)")} {{ free(n, b) }}',2); L('}'); L('free(n, b)'); return p
    if R.random()<.35:  # the array surely moves, or it may get its memory from the arena which is reset
        x=ch('a','b'); y='b' if x=='a' else 'a'; L(f'context.allocator = {x}'); k=ch('1','2','3','4'); e={'1':'1','2':'"lit"','3':'nil','4':"'c'"}[k]
        if R.random()<.45:
            v='xs' if R.random()<.7 or k in '14' else 'st0.names' if k=='2' else 'st0.nodes'
            L(f'xs := make({TY[k]}, 2, a)' if v=='xs' else f'st0: Store; append(&{v}, {e}, {e})'); L(f'if len({v}) == 0 {{ return }}')
            if v=='xs' and k=='2': L('t := strings.clone("abc", b)'); L('if t == "" { return }'); L('xs[0] = t')
            d=ch(f'&{v}[0]',f'{v}[:]',v,f'{v}[1:]'); L(f'd := {d}; _ = d')
            q=[q for q in pool('grow',k) if len(q.params)==1]
            if q and R.random()<.4: q=R.choice(q); p.calls.add(q.i); L(f'f{q.i}(&{v}, k, a, b)')
            if R.random()<.3 and not (v=='xs' and k=='2'): L(ch(f'assign_at(&{v}, 1, ..{v}[:])',f'inject_at(&{v}, {ch(0,1,3)}, ..d[:])' if d[0]!='&' else f'assign_at(&{v}, 1, ..{v}[1:])')); L(f'if len({v}) > 1 {{ {v}[1] = {e} }}'); return p
            L(ch(f'reserve(&{v}, 40)',f'resize(&{v}, 40)',f'append(&{v}, {", ".join([e]*9)})',f'append(&{v}, ..{v}[:]); append(&{v}, ..{v}[:])',f'inject_at(&{v}, 40, {e})',f'assign_at(&{v}, 40, {e})',f'inject_at(&{v}, 0, {", ".join([e]*9)})',f'append_nothing(&{v})',f'shrink(&{v}, 1)',f'reserve(&{v}, 9); shrink(&{v})'))
            if d[0]!='&' and R.random()<.4: L(f'if len(d) > 0 {{ {ch("inject_at","assign_at")}(&{v}, {ch(0,1,9)}, ..d[:]) }}')
            L('d^ = {}' if d[0]=='&' else f'if len(d) > 0 {{ {ch("_ = d[0]","d[0] = {}")} }}'); return p
        p.arena[ch('a','b')]='borrows'; stores=pool('store'); q=[q for q in pool('grow',k) if len(q.params)==1 and q.alloc]; f=ch('context','context','call','call','loop')
        if stores and R.random()<.3: q=R.choice(stores); p.calls.add(q.i); v=ch('st0.names','st0.nodes'); k='2' if v=='st0.names' else '3'; L(f'st0: Store'); L(f'f{q.i}(&st0, "", nil, k, a, b)')
        else:
            v='xs'; L(f'xs: {TY[k]}'); R.random()<.3 and L('reserve(&xs, 0)')
            if f=='call' and q: q=R.choice(q); p.calls.add(q.i); L(f'f{q.i}(&xs, k, a, b)')
            elif f=='loop': p.loops.append([f'owns xs from {ch(x,x,y,"context.allocator")}']); L('for i in 0 ..< 2 {'); L(f'append(&xs, {e})',2); L('}')
            else: L(f'context.allocator = {y}'); L(f'append(&xs, {e})')
        if R.random()<.4: L(f'append(&{v}, {e if v=="xs" else ch(chr(34)+"lit"+chr(34)) if k=="2" else "nil"})')
        L(f'free_all({list(p.arena)[0]})'); L(f'if len({v}) > 0 {{ {v}[0] = {{}} }}'); return p
    # A caller. `arrays` are [place, kind, allocator, whether it's still owned], `derived` are [value, kind, what it depends on].
    current='heap'
    if R.random()<.7: current=ch('a','a','b'); L(f'context.allocator = {current}')
    if R.random()<.45: p.arena['a']='borrows'
    arrays=[]; derived=[]
    for _ in range(ch(1,2)):
        if R.random()<.6: v=new('s'); L(f'{v} := strings.clone("abc", a)'); L(f'if {v} == "" {{ return }}'); ss.append(v)
        else: v=new('n'); L(f'{v} := new(Node, a)'); L(f'if {v} == nil {{ return }}'); ns.append(v)
    def make():
        c=R.random(); k=ch('1','2','2','3','3','4'); v=new('xs'); q=pool('make')
        if c<.4 and q:
            q=R.choice(q); p.calls.add(q.i); k=q.elem; args=[(ch(*ss) if ss else '""') if t=='S' else ch(*ns) if ns else 'nil' for _,t in q.params]; L(f'{v} := f{q.i}({", ".join(args+["k","a","b"])})'); x=q.alloc or '?'; x=current if x.startswith('context') else x
        elif c<.5: L(f'{v}: {TY[k]}'); x=current
        elif c<.6: x=current; e=element(k); L(ch(f'{v} := {TY[k]}{{{e}, {element(k)}}}',f'{v}: {TY[k]} = {{{e}}}',f'{v} := {TY[k]}{{2 = {e}}}'))
        elif c<.68: x=ch('a','b'); L(f'{v}: Store'); R.random()<.7 and L(f'{v} = {{names = make([dynamic]string, {x}), nodes = make([dynamic]^Node, {x})}}') or (x:=current); arrays.append([f'{v}.names','2',x,True]); arrays.append([f'{v}.nodes','3',x,True]); L(f'_ = {v}'); return
        else: x=ch('a','a','b'); L(f'{v} := make({TY[k]}, {ch("","1, ","2, ","0, 3, ")}{x})')
        L(f'_ = {v}'); arrays.append([v,k,x,True])
    def derive(ind=1):
        a=R.choice(arrays); x,k=a[0],a[1]; c=R.random(); v=new('d'); q=[q for q in pool('read') if q.elem[0]==k and q.ret]
        if c<.3 and q:
            q=R.choice(q); p.calls.add(q.i); L(f'{v} := f{q.i}({"&" if q.elem.endswith("p") else ""}{x}, k, a, b); _ = {v}',ind); w={'S':'2','N':'3','i':'p','X':'part2'}[q.ret]
        elif c<.5: L(f'{v} := {x}[:]; _ = {v}',ind); w='part'+k
        elif c<.65: L(f'{v} := {x}; _ = {v}',ind); w='part'+k; ind==1 and R.random()<.5 and arrays.append([v,k,a[2],False])
        elif c<.72 and k=='4': L(f'{v} := string({x}[:]); _ = {v}',ind); w='2'
        else: L(f'if len({x}) == 0 {{ return }}',ind); w='p' if R.random()<.6 else k; L(f'{v} := {"&" if w=="p" else ""}{x}[0]; _ = {v}',ind)
        if ind==1: derived.append([v,w,x])
    def look(d,ind=1):
        v,w,_=d
        if w=='p': L(f'if {v} != nil {{ {v}^ = {{}} }}',ind)
        elif w.startswith('part'): L(f'if len({v}) > 0 {{',ind); use(f'{v}[0]',w[4],ind+1) if R.random()<.6 else L(f'{v}[0] = {{}}',ind+1); L('}',ind)
        else: use(v,w,ind)
    def change(ind=1):
        a=R.choice([a for a in arrays if a[3]] or arrays); x,k=a[0],a[1]; c=R.random(); q=[q for q in pool('grow',k) if not q.alloc or q.alloc in (a[2],'context.allocator')]; t=[q for q in pool('take',k)]; st=pool('store')
        if c<.35 and q: q=R.choice(q); p.calls.add(q.i); args=[(ch(*ss) if ss else '""') if t=='S' else ch(*ns) if ns else 'nil' for _,t in q.params[1:]]; L(f'f{q.i}({", ".join(["&"+x]+args+["k","a","b"])})',ind)
        elif c<.45 and t and ind==1: q=R.choice(t); p.calls.add(q.i); L(f'f{q.i}({x}, k, a, b)',ind); a[3]=False
        elif c<.6 and '.' in x and st: q=R.choice(st); p.calls.add(q.i); L(f'f{q.i}(&{x.split(".")[0]}, {ch(*ss) if ss else chr(34)*2}, {ch(*ns) if ns else "nil"}, k, a, b)',ind)
        else: grow(x,k,ind)
        if R.random()<.85: derived[:]=[d for d in derived if d[2]!=x]
        if not a[3] and R.random()<.85: arrays.remove(a)
    def lose(ind=1):
        c=R.random()
        if c<.45:
            a=R.choice(arrays); L(f'delete({a[0]})',ind); w=R.random()
            if w<.4: L(f'{a[0]} = {ch("{}","nil")}',ind); a[2]=current
            elif ind==1 and w<.9 and len(arrays)>1: arrays.remove(a)
            if R.random()<.85: derived[:]=[d for d in derived if d[2]!=a[0]]
        elif c<.6 and p.arena: L('free_all(a)',ind); arrays[:]=[a for a in arrays if a[2]!='a' or R.random()<.15] or arrays; derived[:]=[d for d in derived if R.random()<.4]
        elif c<.8 and ss: x=R.choice(ss); L(f'delete({x}, a)',ind); ind==1 and ss.remove(x)
        elif ns: x=R.choice(ns); L(f'free({x}, a)',ind); ind==1 and ns.remove(x)
    make()
    for _ in range(R.randint(2,6)):
        arrays or make(); c=R.random(); a=R.choice(arrays); x,k=a[0],a[1]
        if c<.12: make()
        elif c<.4: change()
        elif c<.6: derive(); R.random()<.5 and change(); derived and R.random()<.6 and look(R.choice(derived))
        elif c<.75:
            root=x.split('.')[0]; inv=ch([owns(x,k,a[2] if a[2] in 'ab' else None)],[owns(x,k,a[2] if a[2] in 'ab' else None)],[owns(x,k,None,claim(k,ss if k=='2' else ns) if k in '23' else None)],[f'live {root} from {root}'],[])
            if p.arena and R.random()<.5: inv=inv+['arena(a)']
            p.loops.append(inv); L(ch('for _ in 0 ..< 3 {',f'for e, i in {x} {{\n\t\t_ = e\n\t\tif i > 4 {{ break }}',f'for &e, i in {x} {{\n\t\t_ = e\n\t\tif i > 4 {{ break }}')); r='&e' in p.lines[-1]; R.random()<.6 and grow(x,k,2); r and L('e = {}',2); R.random()<.3 and derive(2); R.random()<.12 and lose(2); L('}')
        elif c<.82 and current!='heap': current=ch('a','b'); L(f'context.allocator = {current}')
        elif c<.86: L(f'if len({x}) > 1 {{'); L(ch(f'_ = {x}[append(&{x}, {element(k)})]',f'{x}[0], {x}[1] = {x}[1], pop(&{x})',f'_ = {x}[append(&{x}, {element(k)}):]'),2); L('}')
        else: L(f'if len({x}) > 0 {{'); use(f'{x}[0]',k,2) if R.random()<.7 else L(f'{x}[0] = {element(k)}',2); L('}')
        if arrays and R.random()<.25: lose()
        if derived and R.random()<.4: look(R.choice(derived))
    arrays or make(); lose(); derived and look(R.choice(derived))
    arrays or make(); a=R.choice(arrays); L(f'if len({a[0]}) > 0 {{'); use(f'{a[0]}[0]',a[1],2); L('}'); return p
def gen_builders(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def pool(role): return [q for q in procs if getattr(q,'role',None)==role][-10:]
    def text(ss): return ch('"lit"','"abc"',*(ss*2))
    def write(b,ss,ind=1):  # `b` is a pointer
        c=R.random(); t=text(ss); d=b[1:]+'.buf' if b[0]=='&' else b+'.buf'
        if c<.3: L(f'strings.write_string({b}, {t})',ind)
        elif c<.6: L(ch(f"strings.write_byte({b}, 'c')",f"strings.write_rune({b}, 'c')",f'strings.write_int({b}, k)',f'strings.write_quoted_string({b}, {t})',f"strings.write_f64({b}, 1, 'f')",f"strings.write_escaped_rune({b}, 'c', '\"')",f'strings.write_bytes({b}, {{1, 2, 3}})'),ind)
        elif c<.7: L(f'_ = strings.builder_grow({b}, {ch(1,20,200)})',ind)
        elif c<.78: L(f'_, _ = strings.builder_replace_all({b}, {ch(t,chr(34)*2,chr(34)+"c"+chr(34))}, {ch(text(ss),chr(34)*2)})',ind)
        elif c<.9: L(ch(f'append(&{d}, "abc")',f"append(&{d}, 'c')"),ind)
        else: L(ch(f'strings.builder_reset({b})',f'_ = strings.pop_byte({b})',f'_, _ = strings.pop_rune({b})'),ind)
    def make(al): return f'strings.builder_make({ch("","0, 8, ","3, ","3, ")}{al})'
    c=R.random(); p.role='make' if c<.2 or i<NP and c<.4 else 'write' if c<.35 or i<NP and c<.8 else 'node' if c<.42 or i<NP else 'text' if c<.6 else 'use'; x=ch('err != nil','err != nil','err != nil','err == nil')
    if p.role=='node':  # the error decides who owns the node
        p.ret='Y'; p.ens=[f'{x} or owns n from a',*ch([],['err == nil or n == nil'],['nil != err or n != nil'])]
        L(ch('n = new(Node, a) or_return','n, err = new(Node, a)','n = new(Node, a); if n == nil { err = .Out_Of_Memory }','n = new(Node, a)')); R.random()<.25 and L(ch('if k == 2 { free(n, a); err = .Invalid_Argument }','if k == 2 { err = .Invalid_Argument }','if k == 2 { free(n, a); return nil, .Out_Of_Memory }')); L('return'); return p
    if p.role=='make':
        p.ret='D'; p.ens=[ch(f'{x} or owns res.buf from a',f'{x} or owns res.buf from a','owns res.buf from a','owns res.buf'),*ch([],['err == nil or owns res.buf'],['err == nil or owns res.buf from context.allocator'])]
        if len(p.ens)==2 and ' or ' not in p.ens[0]: p.ens.pop()
        if R.random()<.3: L('context.allocator = b')
        L(ch('res = '+make('a')+' or_return','res, err = '+make('a'),'res = '+make('a'),'res, err = '+make(ch('a','b')))); R.random()<.4 and (L('if err == nil {'),write('&res',[],2),L('}')); L('return'); return p
    if p.role in ('write','text') and R.random()<.2: p.role='pick' if p.role=='text' else 'swap'
    if p.role=='use' and R.random()<.4: p.role='scene'
    if p.role=='pick':  # one of the texts
        p.params=[('s','S'),('t','S')]; p.ret='S'; p.ens=[ch('live return','live return','live return from s','live return from t')]; L(f'return {ch("s if len(s) > k else t","t if k > 2 else s","s","t[:len(t) / 2]")}'); return p
    if p.role=='swap':  # the array may get another allocator
        p.params=[('x','A'),('s','S')]; p.alloc=None; p.bor=['owns x and owns x.buf']
        if R.random()<.5: L(f'context.allocator = {ch("a","b")}'); write('x',['s'])
        else: L(f'delete(x.buf); x.buf = {ch("{}","make([dynamic]u8, a)","make([dynamic]u8, 3, b)")}')
        R.random()<.3 and write('x',['s']); return p
    if p.role=='scene':  # memory of a builder or a text may be from the arena which is reset, or from freed memory
        u,o=ch(('a','b'),('b','a')); c=R.random(); wr=pool('write')+pool('swap')*2; pi=pool('pick')
        L(f'context.allocator = {ch("a","b")}')
        if c<.6:
            p.arena[o]='borrows'; L(ch(f'x := strings.builder_make({ch("","3, ")}{u})','x: strings.Builder'))
            if R.random()<.3: L('if x.buf == nil { _ = x }')
            if R.random()<.4: L(f'context.allocator = {ch("a","b")}')
            for _ in range(ch(1,1,2)):
                if wr and R.random()<.8: q=R.choice(wr); p.calls.add(q.i); L(f'f{q.i}(&x, "abc", k, a, b)')
                else: write('&x',[])
            if R.random()<.25: p.loops.append(['owns x.buf',f'arena({o})']); L('for _ in 0 ..< 2 {'); L(f'delete(x.buf); x = strings.builder_make(3, {ch("a","b")})',2); L('}')
            L(f'free_all({o})'); L(ch(f'_ = strings.clone(strings.to_string(x), {u})','if len(x.buf) > 0 { x.buf[0] = 1 }','strings.write_byte(&x, 1)')); return p
        # a borrowed text is stored to memory which is `in` the arena, so everything from which it's borrowed must be there too
        p.arena[o]='borrows'; L(f'x := strings.builder_make(3, {u})'); L(f'y := strings.builder_make(3, {ch(u,o,o)}); _ = y'); L(f's := strings.clone("abc", {ch(u,u,o)}); if s == "" {{ return }}')
        t='strings.to_string(x)'; z=ch('strings.to_string(y)','s'); q=R.choice(pi) if pi else None
        if q: p.calls.add(q.i); t=f'f{q.i}({", ".join(R.sample([t,z],2))}, k, a, b)'
        L(f'names := make_one({u}); if len(names) == 0 {{ return }}'); L(f'names[0] = {t}')
        L(ch(f'free_all({o})',f'free_all({o})',f'delete(s, {u})','strings.builder_destroy(&x)','strings.builder_destroy(&y)')); L(f'_ = strings.clone(names[0], {u})'); return p
    if p.role=='text':  # the builder is moved to the arena with its text
        p.params=[('s','S')]; p.ret='S'; p.ens=[ch('return in a','return in a','return in a','return in b','return in context.allocator')]; al=ch('a','a','a','b','context.allocator'); w=pool('write')
        if R.random()<.3: L(f'context.allocator = {ch("a","b")}')
        if R.random()<.2: p.req=['s in a']
        if R.random()<.3: p.arena[ch('a','b')]='borrows'
        L('x: strings.Builder' if R.random()<.25 else f'x := {make(al)}')
        def fill(ind=1):
            if w and R.random()<.5: q=R.choice(w); p.calls.add(q.i); L(f'f{q.i}(&x, s, k, a, b)',ind)
            else: write('&x',['s'],ind)
        for _ in range(ch(0,1,2)):
            if R.random()<.7: fill()
            else: p.loops.append(['owns x.buf'+ch('','','',f' from {al}')]); L('for _ in 0 ..< 3 {'); fill(2); R.random()<.15 and L(ch(f'delete(x.buf); x = {make(ch("a","b"))}','delete(x.buf); x = {}'),2); L('}')
        if p.arena and R.random()<.5: L(f'free_all({list(p.arena)[0]})')
        t=ch('strings.to_string(x)','strings.to_string(x)','string(x.buf[:])'); L(f't := {t}'); c=R.random()
        if c<.15: L("strings.builder_destroy(&x)")
        elif c<.25: fill()
        L('if len(t) > 1 { return t[1:] }') if R.random()<.3 else None
        L(ch('return t','return t','return t','return t if len(t) > 2 else s')); return p
    if p.role=='write':
        p.params=[('x','A'),('s','S')]; al=ch(None,None,'a','context.allocator'); w='owns x and owns x.buf'+(f' from {al}' if al else ''); p.bor=[w]; p.alloc=al
        if R.random()<.3: L('t := strings.to_string(x^); _ = t')
        for _ in range(ch(1,1,2)):
            if R.random()<.7: write('x',['s'])
            else: p.loops.append([ch(w,w,w+' and live s')]); L(f'for _ in 0 ..< {ch(2,3,"k")} {{'); write('x',['s'],2); L('}')
        if R.random()<.1: L('strings.builder_destroy(x)')
        if R.random()<.1: L(f'delete(x.buf); x.buf = {ch("{}","make([dynamic]u8, a)","make([dynamic]u8, 3, b)","make([dynamic]u8, 3, x.buf.allocator)")}')
        if R.random()<.15: L(f'strings.builder_init(x, {ch("","3, ")}{ch("a","b")})')
        if 't := ' in p.lines[0] and R.random()<.5: L('_ = strings.clone(t, b)')
        return p
    if R.random()<.8: L(f'context.allocator = {ch("a","b","b")}')
    if R.random()<.4: p.arena['a']='borrows'
    ss=[]; bs=[]; ts=[]; dead=[]  # strings, builders, texts of builders and copies of builders
    def lose(ind=1):
        c=R.random(); b=R.choice(bs)
        if c<.35: L(f'strings.builder_destroy(&{b})',ind)
        elif c<.5 and p.arena: L('free_all(a)',ind)
        elif c<.6: L(f'delete({b}.buf)',ind); R.random()<.7 and L(f'{b} = {{}}',ind)
        elif c<.7 and ss: x=R.choice(ss); L(f'delete({x}, a)',ind); ss.remove(x)
        elif c<.85: L(f'strings.builder_init(&{b}, {ch("","0, 8, ","3, ")}{ch("a","b")})',ind)
        else: write('&'+b,ss,ind)
    def start():
        b=new('b'); c=R.random(); q=pool('make')
        if c<.35 and q:
            q=R.choice(q); p.calls.add(q.i); e=new('e'); L(f'{b}, {e} := f{q.i}(k, a, b); _ = {e}'); c=R.random()
            if c<.6: L(f'if {e} {ch("!=","!=","!=","==")} nil {{ return }}')
        elif c<.6: L(f'{b}: strings.Builder'); R.random()<.5 and L(f'strings.builder_init(&{b}, {ch("","0, 8, ","3, ")}{ch("a","b")})')
        else: L(f'{b} := {make(ch("a","a","b"))}')
        bs.append(b); L(f'_ = {b}')
    def fill(ind=1):
        b=R.choice(bs); q=pool('write'); w=pool('text')
        if ind==1 and w and R.random()<.35:
            q=R.choice(w); p.calls.add(q.i); v=new('v'); L(f'{v} := f{q.i}({text([x for x in ss])}, k, a, b); _ = {v}'); ts.append(v); return
        if R.random()<.45 and q: q=R.choice(q); p.calls.add(q.i); L(f'f{q.i}(&{b}, {text(ss)}, k, a, b)',ind)
        else: write('&'+b,ss+ts[:1],ind)
    if R.random()<.5: v=new('s'); L(f'{v} := strings.clone("abc", a)'); L(f'if {v} == "" {{ return }}'); ss.append(v)
    start()
    for _ in range(R.randint(2,5)):
        c=R.random(); b=R.choice(bs); q=pool('node')
        if c<.1: start()
        elif c<.4: fill()
        elif c<.6: t=new('t'); L(f'{t} := {ch("strings.to_string(X)","strings.to_string(X)","string(X.buf[:])").replace("X",b)}; _ = {t}'); R.random()<.5 and fill(); R.random()<.6 and L(f'_ = strings.clone({t}, b)'); ts.append(t); R.random()<.4 and ts.clear()
        elif c<.7: d=new('d'); L(f'{d} := {b}; _ = {d}'); R.random()<.5 and fill(); L(ch(f"strings.write_byte(&{d}, 'c')",f'_ = strings.clone(strings.to_string({d}), b)',f'if len({d}.buf) > 0 {{ {d}.buf[0] = 1 }}'))
        elif c<.82: p.loops.append(ch([f'owns {b}.buf'],[f'owns {b}.buf from {ch("a","context.allocator")}'],[f'owns {b}.buf']+(['arena(a)'] if p.arena else []),[])); L('for _ in 0 ..< 3 {'); fill(2); R.random()<.15 and lose(2); L('}')
        elif c<.95 and q:
            q=R.choice(q); p.calls.add(q.i); n,e=new('n'),new('e'); L(f'{n}, {e} := f{q.i}(k, a, b); _, _ = {n}, {e}'); g=ch(f'{e} == nil',f'{e} == nil',f'{e} == .None',f'{e} != nil',f'{e} != .Out_Of_Memory',f'{n} != nil'); L(f'if {g} {{ {n}.value += 1; free({n}, a) }}' if R.random()<.7 else f'if {n} != nil {{ {n}.value += 1 }}')
        else: lose()
        if ts and R.random()<.3: L(f'_ = strings.clone({R.choice(ts)}, b)')
    lose(); R.random()<.4 and L(f'_ = strings.clone({R.choice(ts) if ts else "strings.to_string("+R.choice(bs)+")"}, b)'); return p
def gen_returned(i):  # variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def pool(role): return [q for q in procs if getattr(q,'role',None)==role][-12:]
    p.role=ch('box','box','pair','pair','make','value') if i<2*NP or R.random()<.3 else 'use'
    def call(q,args): p.calls.add(q.i); return f'f{q.i}({", ".join([*args,"k","a","b"])})'
    if p.role=='box':  # `x` and memory in its fields are borrowed
        p.params=[('x','U'),('s','S')]; p.ret=ch('N','N','S'); parts=['owns x','chain(x.first, a)',ch('chain(x.other, a)','chain(x.other, a)','chain(x.other, b)'),'owns x.text',ch('x.name in a','x.name == ""')]
        p.bor=[' and '.join(parts)]
        p.ens=['return via '+(ch('x','x','x.first','x.first','x.other') if p.ret=='N' else ch('x','x.text','x.text','x.name' if 'x.name in a' in parts else 'x','x.first'))]
        for _ in range(ch(0,1,1,2)):
            c=R.random(); q=[q for q in pool('box') if q.ret=='N']
            if c<.25: L('n := new(Node, a); if n != nil { n.next = x.first; x.first = n }' if 'n :=' not in ''.join(p.lines) else 'x.name = "l"')
            elif c<.4: L(f'if m := x.first; m != nil {{ x.first = m.next; {ch("free(m, a)","m.next = x.other; x.other = m","m.next = nil; x.first = m")} }}')
            elif c<.5: L('x.first, x.other = x.other, x.first')
            elif c<.65: L('append(&x.text, s)')
            elif c<.75: L(ch('x.name = s','x.name = ""','x.name = strings.clone(s, a)'))
            elif c<.85 and q: L(f'if w := {call(R.choice(q),["x","s"])}; w != nil {{ {ch("w.value += 1","return w") if p.ret=="N" else "w.value += 1"} }}')
            elif c<.95 and p.ret=='N' and not p.loops: y=ch('x','x','y'); y=='y' and L('y := x.first; _ = y'); p.loops.append([f'e via {y}'] if y=='x' else ['e via y']); L(f'for e := {"y" if y=="y" else ch("x.first","x.other")}; e != nil; e = e.next {{ if e.value == k {{ return e }} }}')
        if p.ret=='N': res=['x.first','x.first','x.other','m']+(['n'] if 'n := ' in ''.join(p.lines) else ['nil']); L('m := x.first; if m != nil { m = m.next }')
        else: res=['string(x.text[:])','string(x.text[:])','x.name','x.name','s','"l"','m']; L('m := ""; if x.first != nil { m = x.first.name }')
        L('_ = m'); r=R.choice(res)
        if r!='nil' and R.random()<.15: L('t := '+r); L(ch('append(&x.text, s)','x.name = "l"','x.first = nil' if R.random()<.3 else 'x.other = x.other')); r='t'
        L(f'return {r}'+(f' if k > 2 else {R.choice(res)}' if R.random()<.4 else '')); return p
    if p.role=='pair':  # some of `p` and `q` are described together
        p.params=[('p','N'),('q','N')]; p.ret='N'; c=R.random(); other=ch('a','a','b')
        if c<.3: p.bor=['two(p, q, a)']
        elif c<.5: p.req=['two(p, q, a)']; p.ens=['chain(p, a) and chain(q, a)']
        elif c<.6: p.req=['chain(p, a) and chain(q, a)']; p.ens=['two(p, q, a)']
        elif c<.85: p.bor=[f'chain(p, a) and chain(q, {other})']
        elif c<.92: p.bor=['chain(p, a)']
        else: p.req=['p in a','q in b']
        p.ens.insert(ch(0,len(p.ens)),f'return via {ch("p","p","q")}'); q=pool('pair'); L('m := p; if m != nil { m = m.next }; _ = m')
        res=['p','p','q','q','m','nil']
        if q and R.random()<.4: L(f'w := {call(R.choice(q),R.sample(["p","q"],2))}'); res+=['w']*4
        L(f'return {R.choice(res)}'+(f' if k > 2 else {R.choice(res)}' if R.random()<.4 else '')); return p
    if p.role=='make':  # the first result owns the second one
        x,y=ch(('first','last'),('first','last'),('last','first')); p.ret='J'; p.ens=[ch(f'chain({x}, a)',f'{x} == nil or owns {x} from a and {x}.next == nil',f'{x} == nil or (owns {x} from a and chain({x}.next, a))')]
        p.ens.insert(ch(0,1),f'{y} via {x}'); L('first = new(Node, a)'); L('if first == nil { return }')
        c=R.random(); L('last = new(Node, a)' if c<.6 else 'last = first' if c<.9 else ''); R.random()<.7 and L('first.next = last' if c<.6 else 'first.value = 1'); R.random()<.1 and L('free(first, a)'); L('return'); return p
    if p.role=='value':  # `v` is a structure with owned and live fields
        p.params=[('v','j')]; p.ret=ch('N','S'); own=R.sample(['chain(v.first, a)','chain(v.other, a)','owns v.text','v.name in a'],ch(1,2,2,3)); p.bor=[' and '.join(own)]
        p.ens=[f'return via {ch("v","v","v.first","v.text","v.name","v.other")}']; res=['v.first','v.other','v.first','nil'] if p.ret=='N' else ['v.name','string(v.text[:])','"l"']
        L(f'return {R.choice(res)}'+(f' if k > 2 else {R.choice(res)}' if R.random()<.4 else '')); return p
    if R.random()<.35: p.arena['b']='borrows'
    ns=[]; rs=[]; has_box=False
    def lit(x): return ch('""',f'"{x}"')
    def use(x,k,ind=1): L(f'if {x} != nil {{ {ch(f"{x}.value += 1",f"{x}.value += 1",f"use_N({x})",f"_ = strings.clone({x}.name, a)")} }}' if k=='N' else f'_ = strings.clone({x}, a)',ind)
    def node(al):
        p.n+=1; n=f'n{p.n}'; L(f'{n} := new(Node, {al}); if {n} == nil {{ return }}'); R.random()<.3 and L(f'{n}.name = strings.clone("n", {al})'); ns.append((n,al)); return n
    def box():
        x,y=node('a'),node(ch('a','a','b')); node('a'); L(f'{x}.next = {ns[-1][0]}'); L('<@x: Box><!x: Box>'); L(f'<x>.first = {ch(x,x,"nil")}; <x>.other = {ch(y,y,"nil")}; append(&<x>.text, "abc"); <x>.name = {lit("l")}'); R.random()<.4 and L('<x>.name = strings.clone("n", a)')
    def lose(ind=1):
        c=R.random(); n,al=R.choice(ns) if ns else ('nil','a')
        if has_box and c<.6: L(ch('drop(<x>.first, a); <x>.first = nil','drop(<x>.first, a); <x>.first = nil','drop(<x>.other, a); <x>.other = nil','append(&<x>.text, "abc")','append(&<x>.text, "abc")','grow(<&x>)','delete(<x>.text); <x>.text = {}','<x>.first = <x>.first.next' if R.random()<.2 else '<x>.name = "l"'),ind)
        elif c<.75: L(f'{ch("free","free","drop")}({n}, {al})',ind)
        elif c<.9 and p.arena: L('free_all(b)',ind)
        else: L(f'{n}.next = nil' if n!='nil' else '_ = k',ind)
    def get():
        nonlocal has_box
        p.n+=1; r=f'r{p.n}'; c=R.random(); c=.1 if c<.5 else c
        if c<.5 and pool('box'):
            if not has_box: box(); has_box=True
            q=R.choice(pool('box')); L(f'{r} := {call(q,["<&x>",ch(lit("s"),"<x>.name")])}; _ = {r}'); rs.append((r,q.ret))
        elif c<.75 and pool('pair'):
            q=R.choice(pool('pair')); x=node('a') if R.random()<.7 else 'nil'; y=node(ch('a','a','b')) if R.random()<.7 or x=='nil' else 'nil'; L(f'{r} := {call(q,[x,y])}; _ = {r}'); rs.append((r,q.ret))
        elif c<.9 and pool('make'):
            L(f'{r}, {r}l := {call(R.choice(pool("make")),[])}; _, _ = {r}, {r}l'); ns.append((r,'a')); ns.append((r+'l','a')); rs.append((r,'N')); rs.append((r+'l','N'))
        elif pool('value'):
            q=R.choice(pool('value')); t=f't{p.n}'; x=node('a'); y=node('a') if R.random()<.5 else 'nil'
            L(f'{t} := make([dynamic]u8, 2, a)'); L(f'{r} := {call(q,[f"{{first = {x}, other = {y}, text = {t}, name = {lit(chr(108))}}}"])}; _ = {r}'); R.random()<.4 and L(f'delete({t})'); rs.append((r,q.ret))
    for _ in range(ch(1,1,2)): get()
    for _ in range(ch(1,2,2,3)):
        c=R.random()
        if c<.55: lose()
        elif c<.65: get()
        elif c<.75: p.loops.append(ch([],['chain(x.first, a)'] if has_box else [])); L('for _ in 0 ..< 2 {'); lose(2) if R.random()<.5 else rs and use(*R.choice(rs),2); L('}')
        if rs and R.random()<.8: use(*rs[-1] if R.random()<.7 else R.choice(rs))
    if rs: use(*R.choice(rs))
    if rs and R.random()<.3 and has_box: r,k=R.choice(rs); L(f'{"drop" if k=="N" else "delete"}({r}, a)')
    return p
def gen_previous(i):  # variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind='C'
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    pool=[q for q in procs if q.role=='op'][-20:]; p.role='op' if i<2*NP or R.random()<.35 else 'use'
    if p.role=='op':
        p.params=[('x','u'),('n','N')]; e,g=ch(('first','last'),('first','last'),('last','first')); al=ch('','',' from a'); E,G=f'x.{e}',f'x.{g}'; can=lambda y: f'{y} == nil or owns {y}{al}'
        own=[f'({can(E)})']; n=f'owns n{al}'; kind=R.randrange(12)
        if kind<2: L(f'n.next = {E}; {E} = n'); p.ens=[n,f'{E} == n',f'n.next == old({E})',can('n.next'),f'{G} == old({G})',f'old({E}) != nil ==> n.next.next == old({E}.next)']
        elif kind==2: p.ret='N'; L(f'r := {E}; {E} = {ch("nil","n")}; return r'); p.ens=[n,f'return == old({E})',can(f'old({E})'),f'{E} == {"nil" if "= nil" in p.lines[0] else "n"}']
        elif kind<5: p.ret='N'; L(f'r := {E}; if r != nil {{ {E} = r.next }}; return r'); p.ens=[n,f'return == old({E})',can('return'),f'old({E}) != nil ==> {E} == old({E}.next)',f'old({E}) == nil ==> {E} == nil']
        elif kind==5: own.append(f'({can(G)})'); L(f'{E}, {G} = {G}, {E}'); p.ens=[n,f'{E} == old({G})',f'{G} == old({E})',can(ch(E,f'old({E})')),can(ch(G,f'old({G})'))]
        elif kind==6: al=' from a'; own=[]; n='owns n from a'; L('if x.is_set { free(n, a) }; x.is_set = !x.is_set'); p.ens=['old(x.is_set) or owns n from a',ch('old(x.is_set) ==> !x.is_set','!old(x.is_set) ==> x.is_set'),f'{E} == old({E})']
        elif kind==7: al=' from a'; own=[f'({can(E)})']; n='owns n from a'; L(f'free({E}, a); {E} = n'); p.ens=[n,f'{E} == n',f'{G} == old({G})']
        elif kind==8: L(f'n.next, {E} = {E}, n.next'); p.ens=[n,f'n.next == old({E})',f'{E} == old(n.next)',can(f'old({E})')]
        elif kind==9: own=[f'row({E}, a)']; L(f'{ch("x.is_set = true",f"{G} = n","n.next = nil")}; {E} = nil'); p.ens=[n,f'row(old({E}), a)',f'{E} == nil']
        elif kind==10: L(f'for j in 0 ..< k {{ x.is_set = !x.is_set{ch("",f"; {E}, {G} = {G}, {E}")} }}'); p.loops.append([f'owns x and {E} == old({E})',f'{G} == old({G})']); p.ens=[n,can(E),f'{E} == old({E})',f'{G} == old({G})']
        else: L(f'if m := {E}; m != nil {{ {E} = m.next; m.next = n }}'); p.ens=[n,f'old({E}) != nil ==> owns old({E}) and {E} == old({E}.next)',f'old({E}) == nil ==> {E} == nil']
        c=R.random(); e2=p.ens
        if c<.4:  # one of the assertions is wrong, or it's true by chance
            j=R.randrange(len(e2)); refs=list(re.finditer(r'old\([^()]*\)|\bx\.\w+(?:\.\w+)*|\bn\.next\b(?:\.\w+)*',e2[j])); m=R.choice(refs) if refs else None
            def wrong(y): return y[4:-1] if y[:3]=='old' and R.random()<.6 else y.replace('first','?').replace('last','first').replace('?','last') if R.random()<.5 else y if y[:3]=='old' else f'old({y})'
            if m: e2[j]=e2[j][:m.start()]+wrong(m[0])+e2[j][m.end():]
        elif c<.5: p.lines.insert(0,'\t'+ch(f'{E} = {G}','n.next = nil',f'{E} = n','x.is_set = !x.is_set'))
        elif c<.55: p.lines.insert(0,f'\tfree({ch(E,"n")}, a)')
        req=['owns x',n]+own
        if kind==10: req=['owns x',n,f'({can(E)})']
        p.req=[' and '.join(req)]; p.ens=['owns x']+R.sample(e2,max(1,len(e2)-ch(0,0,1,1,2)))
        p.ens.sort(key=lambda y: (y!='owns x',y!=n))
        if R.random()<.4:  # `owns` can also be before the assertion which says what it is
            p.ens=p.ens[:2]+sorted(p.ens[2:],key=lambda y: 'owns' not in y)
        return p
    names=[]; heap=[]
    def node(ind=1):
        p.n+=1; n=f'n{p.n}'
        if R.random()<.15: L(f'<@{n}: Node><!{n}: Node>',ind); names.append((f'<&{n}>',f'<{n}>')); return f'<&{n}>'
        L(f'{n} := new(Node, a); if {n} == nil {{ return }}',ind); names.append((n,n)); heap.append(n); return n
    L(f'<@x: Ends><!x: Ends>'); L(f'<x>.is_set = {ch("true","false","k > 2")}')
    if R.random()<.5: L(f'<x>.first = {node()}')
    if R.random()<.25: L(f'<x>.last = {node()}')
    places=['<x>.first','<x>.first','<x>.last']; rs=[]
    def call(ind=1):
        if not pool: return
        q=R.choice(pool); arg=node(ind) if R.random()<.8 or not names else R.choice(names)[0]; p.calls.add(q.i); t=f'f{q.i}(<&x>, {arg}, k, a, b)'
        if q.ret: p.n+=1; r=f'r{p.n}'; L(f'{r} := {t}; _ = {r}',ind); rs.append(r); places.append(r)
        else: L(t,ind)
    def pick():
        y=R.random()
        if y<.45 and names: return R.choice(names)[1]
        return R.choice(rs if rs and y<.65 else places+['<x>.first.next'])
    def lose(ind=1): y=pick(); y=heap and R.random()<.4 and R.choice(heap) or y; L(f'if {y} != nil {{ free({y}, a) }}' if '<n' not in y else f'{y}.next = nil',ind)
    def use(ind=1): y=pick(); L(f'if {y} != nil {{ {y}.value += 1 }}' if '<n' not in y else f'{y}.value += 1',ind)
    call()
    for _ in range(ch(1,2,2,3,4)):
        c=R.random()
        if c<.35: call()
        elif c<.45:
            h,m,o=list(heap),list(names),len(rs); L('{'); call(2); L('}'); heap[:]=h; names[:]=m; places[:]=[y for y in places if y not in rs[o:]]; del rs[o:]
        elif c<.75: lose()
        else: use()
    use(); R.random()<.5 and use()
    return p
def gen_owned(i):  # leaves are always from `a`, arrays from `b`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def pool(role,e=None,t=None): return [q for q in procs if q.role==role and (not e or q.elem==e) and (not t or q.shape==t)][-12:]
    def body(e,x,w=None):  # what is owned by the element `x`, with `w` it's `m`aybe missing or its allocator isn't known (`u`)
        if e=='L': return f'owns {x}' if w=='u' else f'({x} == nil or owns {x} from a)' if w=='m' else f'owns {x} from a'
        if e=='T': return f'owns {x}' if w=='u' else f'owns {x} from a'
        return f'(owns {x}.text from a and ({x}.is_on ==> owns {x}.leaf from a))' if w!='m' else f'(owns {x}.text from a and ({x}.leaf == nil or owns {x}.leaf from a))'
    def each(v,e,w,part=''): x=new('x'); return f'each {x} in {v}{part}: {body(e,x,w)}'
    def fresh(e,ind):  # a new owned element or an empty one
        v=new('n')
        if e=='L': L(f'{v} := new(Leaf, a)',ind); R.random()<.5 and L(f'if {v} == nil {{ return{RET} }}',ind)
        elif e=='T': L(f'{v} := strings.clone("abc", a)',ind)
        else: L(f'{v}: Item',ind); R.random()<.6 and L(f'{v}.text = strings.clone("abc", a)',ind); R.random()<.6 and L(f'{v}.leaf = new(Leaf, a); {v}.is_on = {v}.leaf != nil',ind)
        L(f'_ = {v}',ind); return v
    def lose(e,x,ind):
        if e=='L': L(f'free({x}, a)',ind)
        elif e=='T': L(f'delete({x}, a)',ind)
        else: L(f'delete({x}.text, a)',ind); R.random()<.9 and L(f'if {x}.is_on {{ free({x}.leaf, a) }}' if R.random()<.85 else f'free({x}.leaf, a)',ind)
    def touch(e,x,ind):
        v=new('t')
        if e=='L': L(f'if {v} := {x}; {v} != nil {{ {v}.value += 1 }}',ind)
        elif e=='T': L(f'if {v} := {x}; len({v}) > 0 {{ touched += int({v}[0]) }}',ind)
        else: L(f'if {v} := {x}; {v}.is_on && {v}.leaf != nil {{ {v}.leaf.value += 1; touched += len({v}.text) }}' if R.random()<.5 else f'if {v} := {x}.text; len({v}) > 0 {{ touched += int({v}[0]) }}',ind)
    EMPTY={'L':'nil','T':'""','I':'{}'}; RET=''
    def scene(v,q,e,ind=1,extra=()):  # one change of the array `v`, `q` is a pointer to it, or None for slices
        idx=lambda: ch('0','0','1','k',f'len({v}) - 1',*extra); i1,i2,i3=idx(),idx(),idx(); c=R.random()
        if R.random()<.7: i2=i1
        need=new('c'); L(f'if {need} := len({v}); {need} > {ch(1,1,2)} && k < {need} {{',ind); ind+=1
        def one():
            c=R.random(); x=f'{v}[{i1}]'; part=ch(x,x,x,f'{v}[:][{i1}]',f'{v}[1:][0]',f'{v}[0:k + 1][k]')
            if c<.3:
                w=part
                if R.random()<.4: w=new('o'); L(f'{w} := {part}; _ = {w}',ind)
                elif R.random()<.2 and e=='L': w=new('p'); L(f'{w} := &{part}',ind); w+='^'
                lose(e,w,ind); u=R.random(); z=f'{v}[{i2}]' if R.random()<.8 or not w.endswith('^') else w
                if u<.3 or not q and u<.5: n=EMPTY[e]; L(f'{z} = {n}',ind)
                elif u<.55 or not q: n=fresh(e,ind); L(f'{z} = {n}',ind)
                elif u<.95: L(ch(f'ordered_remove({q}, {i2})',f'unordered_remove({q}, {i2})',f'remove_range({q}, {i2}, {i2} + 1)',f'pop({q})',f'pop_front({q})',f'_, _ = pop_safe({q})'),ind)
                if R.random()<.15: touch(e,w,ind)
            elif c<.42: L(f'{v}[{i1}], {v}[{i3}] = {v}[{i3}], {v}[{i1}]',ind)
            elif c<.5: touch(e,x,ind)
            elif c<.58: w=new('o'); L(f'{w} := {x}',ind); L(f'{v}[{i2}] = {EMPTY[e]}',ind); lose(e,w,ind)
            elif c<.62 and e=='I': L(ch(f'if {x}.is_on {{ free({x}.leaf, a) }}; {x}.is_on = false',f'if !{x}.is_on {{ {x}.leaf = new(Leaf, a); {x}.is_on = {x}.leaf != nil }}',f'{x}.is_on = {ch("false","true")}',f'delete({x}.text, a); {x}.text = ""',f'free({x}.leaf, a); {x}.leaf = nil; {x}.is_on = false'),ind)
            elif c<.66: L(f'copy({v}[1:], {v}[:])' if R.random()<.5 else f'{v}[{i1}] = {v}[{i2}]',ind)
            elif q and c<.78:
                w=new('o'); t=ch('pop','pop_front','safe'); 
                if t=='safe': L(f'{w}, _ := {ch("pop_safe","pop_front_safe")}({q})',ind)
                elif R.random()<.5: L(f'{w} := {t}({q})',ind)
                else: L(f'{w} := {x}; {ch("ordered_remove","unordered_remove")}({q}, {i2})',ind)
                L(f'_ = {w}',ind); u=R.random()
                if u<.6: lose(e,w,ind)
                if u>.5: L(ch(f'append({q}, {w})',f'inject_at({q}, {ch("0","1","len("+v+")")}, {w})'),ind)
                if R.random()<.3: touch(e,w,ind)
            elif q and c<.92:
                n=fresh(e,ind); m=fresh(e,ind) if R.random()<.25 else None; xs=n+(f', {m}' if m else ''); u=R.random(); at=ch(i1,'0',f'len({v})',f'len({v}) + 2','k','9')
                if u<.3: L(f'append({q}, {xs})',ind)
                elif u<.45 and not m: L(f'if {new("c")} := append({q}, {n}); c{p.n} == 0 {{',ind); lose(e,n,ind+1); L('}',ind)
                elif u<.75:
                    t=new('c'); f=ch('inject_at','inject_at','assign_at')
                    if f=='assign_at' and R.random()<.8: lose(e,f'{v}[1]',ind); L(f'{v}[1] = {EMPTY[e]}',ind); at='1'; m and lose(e,m,ind); xs=n
                    L(f'if {t}, _ := {f}({q}, {at}, {xs}); !{t} {{',ind); lose(e,n,ind+1); L('}',ind)
                else: L(f'{ch("inject_at","assign_at")}({q}, {at}, {xs})',ind)
                if R.random()<.15: touch(e,n,ind)
            elif q: L(ch(f'reserve({q}, {ch(0,30)})',f'shrink({q}{ch("",", 1")})',f'resize({q}, {ch(0,1,2,8)})',f'clear({q})',f'append_nothing({q})',f'remove_range({q}, {ch(0,1)}, {ch(1,2)})',f'resize({q}, len({v}) {ch("+ 1","- 1")})'),ind)
        for _ in range(ch(1,1,2)): one()
        L('}',ind-1)
    def whole(v,e,w,al='b'): return f'owns {v}'+(f' from {al}' if al else '')+f' and {each(v,e,w)}'
    def eat(v,e,w,own,ind=1):  # frees all elements, `own` says that the array is owned
        c=R.random(); x=new('e'); h=f'{own} and '; off=R.random()<.06
        if c<.35: p.loops.append([h+each(v,e,w,f'[index({x}):]')]); L(f'for {x} in {v} {{',ind); lose(e,x,ind+1); R.random()<.1 and touch(e,ch(x,f'{v}[0]'),ind+1); L('}',ind)
        elif c<.5: j=new('j'); p.loops.append([h+each(v,e,w,f'[{j}:]')]); L(f'for {x}, {j} in {v} {{',ind); L(f'_ = {x}',ind+1); lose(e,f'{v}[{j}]' if R.random()<.5 else x,ind+1); L('}',ind)
        elif c<.65: j=new('j'); p.loops.append([h+each(v,e,w,f'[{j}:]')]); L(f'for {j} in {ch(0,0,0,1)} ..< len({v}) {{',ind); lose(e,f'{v}[{j}{" - 1" if off else ""}]',ind+1); L('}',ind)
        elif c<.8: j=new('j'); p.loops.append([h+each(v,e,w,f'[{j}:]')]); L(f'for {j} := 0; {j} < len({v}); {j} += {2 if off else 1} {{',ind); lose(e,f'{v}[{j}]',ind+1); L('}',ind)
        elif c<.9: j=new('j'); p.loops.append([h+each(v,e,w,f'[:{j}]')]); L(f'for {j} := len({v}); {j} > 0; {j} -= 1 {{',ind); lose(e,f'{v}[{j} - 1]',ind+1); L('}',ind)
        else: p.loops.append([h+each(v,e,w)]); L(f'for &{x} in {v} {{',ind); lose(e,x,ind+1); L(f'{x} = {EMPTY[e]}',ind+1); L('}',ind)
    def fill(v,q,e,w,own,count):
        h=f'{own} and '; c=R.random(); j=new('j')
        if q:
            p.loops.append([h+each(v,e,w)]); L(f'for _ in 0 ..< {count} {{'); n=fresh(e,2); e=='L' and w!='m' and L(f'if {n} == nil {{ break }}',2); L(f'append({q}, {n})' if R.random()<.85 else f'inject_at({q}, 0, {n})',2); L('}')
        elif c<.5: p.loops.append([h+each(v,e,w,f'[:{j}]')]); L(f'for {j} in 0 ..< len({v}) {{'); n=fresh(e,2); L(f'{v}[{j}] = {n}',2); L('}')
        else: x=new('e'); p.loops.append([h+each(v,e,w,ch(f'[:{j}]',''))]); L(f'for &{x}, {j} in {v} {{'); n=fresh(e,2); L(f'_ = {j}',2); L(f'{x} = {n}' if R.random()<.5 else f'{v}[{j}] = {n}',2); L('}')
    e=p.elem=ch('L','L','L','T','I'); w=p.weak=ch('m','m',None) if e!='T' else None; c=R.random()
    p.role='make' if i<4 or c<.15 else 'change' if c<.45 else 'eat' if c<.57 else 'read' if c<.66 else 'part' if c<.74 else 'use'
    if p.role=='make':
        t=p.shape=ch('s','d'); p.ret=t+e; RET=' nil' if t=='s' else ' {}'; p.ens=[whole('return',e,w)]; n=ch('1','2','3','k','k')
        L(f'xs := make({TY[t+e]}, {"" if t=="d" and R.random()<.6 else n+", "}b)')
        if R.random()<.85: fill('xs','&xs' if t=='d' else None,e,w,'owns xs from b',n)
        if R.random()<.4: scene('xs','&xs' if t=='d' else None,e)
        L('return xs'); return p
    if p.role=='change':
        t=p.shape=ch('s','p','p'); p.params=[('xs',t+e)]; v='xs' if t=='s' else 'xs^'; q='xs' if t=='p' else None; h='owns xs and ' if q else ''; al=ch(None,'b'); p.bor=[h+whole(v,e,w,al)]
        if R.random()<.3: j=new('e'); p.loops.append([h+whole(v,e,w,al)]); L(f'for {j} in {v} {{'); touch(e,j,2) if R.random()<.7 else scene(v,None,e,2); L('}')
        if q and R.random()<.2:  # keeps only some elements
            j,x=new('j'),new('e'); own=f'{h}owns {v}'; p.loops.append([f'{own} and {each(v,e,w,f"[:{j}]")} and {each(v,e,w,f"[index({x}):]")}']); L(f'{j} := 0'); L(f'for {x} in {v} {{'); L(f'if k > {ch(2,3)} {{',2); lose(e,x,3); L('} else {',2); L(f'{v}[{j}] = {x}',3); L(f'{j} += 1',3); L('}',2); L('}'); L(f'resize({q}, {j})')
        for _ in range(ch(1,1,2)): scene(v,q,e)
        return p
    if p.role=='eat':
        t=p.shape=ch('s','d'); p.params=[('xs',t+e)]; p.req=[whole('xs',e,w)]; scene('xs',None,e) if R.random()<.2 else 0; eat('xs',e,w,'owns xs from b'); R.random()<.15 and touch(e,'xs[0]',1); L('delete(xs)' if t=='d' else 'delete(xs, b)'); return p
    if p.role=='read':
        p.shape='s'; p.params=[('xs','s'+e)]; 
        if e=='L': p.ret='L'; p.ens=['return via xs']; L('for x in xs { if x != nil && x.value >= k { return x } }'); L('return nil')
        elif e=='T': p.ret='S'; p.ens=['return via xs']; L('if len(xs) == 0 { return "" }'); L('return xs[len(xs) - 1][:1]' if R.random()<.4 else 'return xs[0]')
        else: j=new('e'); L(f'for &{j} in xs {{'); L(ch(f'if {j}.leaf != nil {{ {j}.leaf.value += 1 }}',f'{j}.is_on = true',f'touched += len({j}.text)'),2); L('}')
        return p
    if p.role=='part':  # owns only some elements
        p.shape='s'; p.params=[('xs','s'+e),('m','n')]; low=p.low=R.random()<.5; part='[m:]' if low else '[:m]'; p.req=[f'owns xs and {each("xs",e,w,part)}']; j=new('j')
        if R.random()<.3: p.bor,p.req=p.req,[]; L(f'if {ch("m < len(xs)","m > 0")} {{'); touch(e,f'xs[{ch("m","m - 1","0")}]',2); L('}')
        else: p.loops.append([f'owns xs and {each("xs",e,w,f"[{j}:]" if low else f"[{j}:m]")}']); L(f'for {j} := {"m" if low else 0}; {j} < {"len(xs)" if low else "m"}; {j} += 1 {{'); lose(e,f'xs[{j}]',2); L('}')
        return p
    # A caller, it makes an array, changes it and frees it.
    if R.random()<.2: p.arena['a']='borrows'
    t=p.shape=ch('s','d','d'); qs=pool('make',e,t)
    if qs and R.random()<.7: q=R.choice(qs); w=q.weak; p.calls.add(q.i); L(f'xs := f{q.i}(k, a, b)')
    else: L(f'xs := make({TY[t+e]}, {ch("","3, ") if t=="d" else "3, "}b)'); fill('xs','&xs' if t=='d' else None,e,w,'owns xs from b',3)
    Q='&xs' if t=='d' else None; out=None
    if R.random()<.35:  # one element is freed, moved or borrowed, then another one is used, it's accepted only when they surely differ
        o,i,j=new('o'),R.randrange(3),R.randrange(4); z='.text' if e=='I' else ''; L('if len(xs) < 3 { return }'); rs=[q for q in pool('read',e) if q.ret]; kind='L' if e=='L' else 'T'
        if rs and R.random()<.4: q=R.choice(rs); p.calls.add(q.i); L(f'{o} := f{q.i}(xs[{ch("",1,2)}:], k, a, b); _ = {o}'); lose(kind,f'xs[{i}]{z}',1); touch(kind,o,1)
        else:
            L(f'{o} := xs[{i}]{z}; _ = {o}'); n=ch('nil' if e=='L' else '{}','xs[1]')
            for _ in range(ch(1,1,2)): L(ch(f'ordered_remove(&xs, {ch(0,1)})','_ = pop_front(&xs)',f'unordered_remove(&xs, {ch(0,1)})',f'inject_at(&xs, {ch(0,1)}, {n})','_ = pop(&xs)','remove_range(&xs, 0, 2)','clear(&xs)','resize(&xs, 2)','append_nothing(&xs)','xs[0], xs[1] = xs[1], xs[0]') if Q else ch('xs[0], xs[1] = xs[1], xs[0]',f'xs[1] = {n}','copy(xs, xs[1:])'))
            lose(kind,o,1); L(f'if len(xs) > {j} {{'); touch(e,f'xs[{j}]',2); R.random()<.4 and lose(kind,f'xs[{j}]{z}',2); L('}')
        return p
    for _ in range(ch(1,2,3,4)):
        c=R.random(); qs=[q for q in pool('change',e) if (q.shape=='s' or Q) and (q.weak==w or R.random()<.1)]
        if c<.3 and qs: q=R.choice(qs); p.calls.add(q.i); L(f'f{q.i}({"&xs" if q.shape=="p" else "xs" if t=="s" else "xs[:]" if R.random()<.05 else "xs"}, k, a, b)') if q.shape=='p' or t=='s' else 0
        elif c<.45 and pool('read',e):
            q=R.choice(pool('read',e)); p.calls.add(q.i); g=f'f{q.i}(xs[{ch("","1" if R.random()<.3 else "")}:], k, a, b)'
            if q.ret: out=new('r'); L(f'{out} := {g}; _ = {out}')
            else: L(g)
        elif c<.55 and pool('part',e) and t=='s': q=R.choice(pool('part',e)); p.calls.add(q.i); m=ch('0','1','len(xs)','k'); L(f'if {m} <= len(xs) {{'); L(f'f{q.i}(xs, {m}, k, a, b)',2); R.random()<.3 and touch(e,'xs[0]',2); L('}')
        elif c<.62: out=new('r'); L(f'if len(xs) == 0 {{ return }}'); L(f'{out} := xs[{ch(0,"len(xs) - 1")}]{".text" if e=="I" else ""}; _ = {out}')
        elif c<.68: j=new('e'); p.loops.append([ch('xs via xs','owns xs from b and '+each('xs',e,w))]); L(f'for {j} in xs {{'); touch(e,j,2); L('}')
        elif c<.73 and p.arena: L('free_all(a)')
        else: scene('xs',Q,e)
        if out and R.random()<.5: touch('L' if e=='L' else 'T',out,1)
    qs=[q for q in pool('eat',e,t) if q.weak==w or R.random()<.1]
    if qs and R.random()<.5: q=R.choice(qs); p.calls.add(q.i); L(f'f{q.i}(xs, k, a, b)')
    else: eat('xs',e,w,'owns xs from b'); R.random()<.2 and touch(e,'xs[0]',1); L('delete(xs)' if t=='d' else 'delete(xs, b)')
    if out and R.random()<.3: touch('L' if e=='L' else 'T',out,1)
    return p
# Types: E leaf, C chain, T tree with a slice of children, U tree with two of them, B table of chains, R rows of leaves, F array of leaves,
# M grid of leaves, O pool of arrays. `b` is used only for the outer array of rows.
NESTED=TY
def gen_nested(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.inner={}; RET=''
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def pool(role,t): return [q for q in procs if q.role==role and q.shape==t][-12:]
    def leaf(x): return ch(f'({x} == nil or owns {x} from a)',f'leaf({x}, a)')
    def own(t,v,named=None):  # owned memory of the value
        named=R.random()<.6 if named is None else named; x,y=new('x'),new('y'); z='' if t in 'FR' else f'owns {v} from a and '
        if t=='E': return leaf(v)
        if t=='C': return f'chain({v}, a)'
        if t in 'TU' or named: return f'{PRED[t]}({v}, a{", b" if t=="R" else ""})'
        return z+{'B':f'each {x} in {v}.buckets: chain({x}, a)','R':f'owns {v} from b and each {x} in {v}: (owns {x} from a and each {y} in {x}: {leaf(y)})','F':f'each {x} in {v}: {leaf(x)}','M':f'each {x} in {v}.rows: each {y} in {x}: {leaf(y)}','O':f'owns {v}.lists from a and each {x} in {v}.lists: each {y} in {x}: {leaf(y)}'}[t]
    INNER={'T':'T','U':'U','B':'C'}
    def place(t,v):  # an element
        j=lambda n: ch(0,0,n-1,f'k % {n}',f'j % {n}')
        return {'T':lambda: f'{v}.children[{ch(0,0,1,"k","j")}]','U':lambda: f'{v}.pair[{j(2)}]','B':lambda: f'{v}.buckets[{j(3)}]','R':lambda: f'{v}[{ch(0,0,1,"j")}][{ch(0,0,1,"k")}]','F':lambda: f'{v}[{j(3)}]','M':lambda: f'{v}.rows[{j(2)}][{j(2)}]','O':lambda: f'{v}.lists[{ch(0,0,1,"k")}][{j(2)}]'}[t]()
    def kill(t,x,ind):
        if t=='E': L(f'free({x}, a)',ind); return True
        qs=pool('eat',t)
        if not qs: L(f'free({x}, a)',ind) if R.random()<.2 else touch(t,x,ind); return False
        q=R.choice(qs); p.calls.add(q.i); L(f'f{q.i}({x}, k, a, b)',ind); return True
    def fresh(t): 
        qs=pool('make',t)
        if t!='E' and qs and R.random()<.5: q=R.choice(qs); p.calls.add(q.i); return f'f{q.i}(k, a, b)'
        return ch(f'new({NESTED[t][1:]}, a)',f'new({NESTED[t][1:]}, a)','nil')
    def touch(t,x,ind):
        v=new('t'); e=INNER.get(t,'E')
        if t in 'EC' or t!='F' and t!='R' and R.random()<.4: L(f'if {v} := {x}; {v} != nil {{ {v}.value += 1 }}',ind)
        elif t=='T': L(f'if {v} := {x}; {v} != nil && len({v}.children) > 0 {{ if c := {v}.children[0]; c != nil {{ c.value += 1 }} }}',ind)
        elif t=='R': L(f'if {v} := {x}; len({v}) > 1 && len({v}[1]) > 0 && {v}[1][0] != nil {{ {v}[1][0].value += 1 }}',ind)
        elif t=='O': L(f'if {v} := {x}; {v} != nil && len({v}.lists) > 0 && {v}.lists[0][1] != nil {{ {v}.lists[0][1].value += 1 }}',ind)
        elif t=='F': L(f'if {v} := {x}; {v}[1] != nil {{ {v}[1].value += 1 }}',ind)
        else: q=place(t,v); L(f'if {v} := {x}; {v} != nil && {q} != nil {{ {q}.value += 1 }}',ind)
    def guard(t,v): return {'T':f'{v} != nil && len({v}.children) > 1 && k < len({v}.children) && j < len({v}.children)','U':f'{v} != nil','R':f'len({v}) > 1 && j < len({v}) && len({v}[0]) > 1 && len({v}[1]) > 1 && len({v}[j]) > 1 && k < len({v}[0]) && k < len({v}[1]) && k < len({v}[j])','O':f'{v} != nil && len({v}.lists) > 1 && k < len({v}.lists)'}.get(t,'k >= 0')
    def scene(t,v,ind=1,is_const=False):
        if t in 'EC': touch(t,v,ind); return
        e=INNER.get(t,'E'); L(f'if {guard(t,v)} {{',ind); ind+=1; x,y=place(t,v),place(t,v); y=x if R.random()<.7 else y; c=R.random()
        for _ in range(ch(1,1,2)):
            c=R.random()
            if c<.3:
                w=x
                if R.random()<.4: w=new('o'); L(f'{w} := {x}; _ = {w}',ind)
                elif R.random()<.2 and (not is_const or t!='F'): w=new('q'); L(f'{w} := &{x}',ind) if t!='F' else L(f'{w} := {x}',ind); w+='^' if t!='F' else ''
                if kill(e,w,ind) and R.random()<.93: L(f'{y} = {fresh(e) if R.random()<.5 else "nil"}',ind)
                R.random()<.12 and touch(e,w,ind)
            elif c<.45: L(f'{x}, {place(t,v)} = {place(t,v)}, {x}' if R.random()<.3 else f'{x}, {y} = {y}, {x}',ind)
            elif c<.55: touch(e,x,ind)
            elif c<.68: w=new('o'); L(f'{w} := {x}; {y} = {ch("nil",fresh(e))}',ind); kill(e,w,ind)
            elif c<.74: L(f'{x} = {y}',ind) if R.random()<.5 else L(f'{x} = {fresh(e)}',ind)
            elif c<.86 and t in 'UFMB':  # a copy of the whole array
                part={'U':'.pair','F':'','M':'.rows','B':'.buckets'}[t]; w=new('w'); g={'U':lambda s: f'{s}[{ch(0,1)}]','F':lambda s: f'{s}[{ch(0,1,2)}]','B':lambda s: f'{s}[{ch(0,1,2)}]','M':lambda s: f'{s}[{ch(0,1)}][{ch(0,1)}]'}[t]
                L(f'{w} := {v}{part}; _ = {w}',ind); z=g(w); R.random()<.3 and L(f'{x} = nil' if R.random()<.5 else f'{z} = nil',ind)
                kill(e,z,ind); s=f'{v}{part}'+z[len(w):]; u=R.random()
                if u<.6: L(f'{s} = nil',ind)
                elif u<.8: L(f'{z} = nil; {v}{part} = {w}',ind)
                elif u<.9: touch(e,g(w),ind)
            elif c<.92 and t in 'RM':  # whole rows
                r=f'{v}' if t=='R' else f'{v}.rows'; L(f'{r}[0], {r}[1] = {r}[1], {r}[0]' if R.random()<.8 else f'{r}[0] = {r}[1]',ind)
            elif c<.96 and t in 'TUB': w=new('l'); L(f'for {w} in {v}.{dict(T="children",U="pair",B="buckets")[t]} {{',ind); p.loops.append([own(t,v)] if R.random()<.8 and t=='B' else [f'owns {v} from a and '+(f'owns {v}.children from a and ' if t=='T' else '')+f'each x in {v}.{dict(T="children",U="pair",B="buckets")[t]}: {PRED[e]}(x, a)']); touch(e,w,ind+1); L('}',ind)
            else: touch(t,v,ind)
        L('}',ind-1)
    def eat(t,v,ind=1,self_=None):  # frees everything
        bad=R.random()<.06; x,y=new('e'),new('e')
        def one(e,z,i):
            if self_ and e==t: p.calls.add(p.i); L(f'f{p.i}({z}, k, a, b)',i); return
            kill(e,z,i) or L(f'free({z}, a)',i)
        rest=lambda s,i: f'{s}[{ch("index("+i+")",) if not bad else "0"}:]'
        if t=='C': n=new('n'); L(f'{n} := {v}',ind); p.loops.append([f'chain({n}, a)']); L(f'for {n} != nil {{ m := {n}.next; free({n}, a); {n} = {"m" if not bad else n+".next"} }}',ind)
        elif t in 'TUB':
            s=v+dict(T='.children',U='.pair',B='.buckets')[t]; e=INNER[t]; h=f'owns {v} from a and '+(f'owns {s} from a and ' if t=='T' else ''); z=new('x')
            L(f'if {v} == nil {{ return{RET} }}',ind) if R.random()<.97 else None; c=R.random()
            if c<.5: p.loops.append([h+f'each {z} in {rest(s,x)}: {PRED[e]}({z}, a)']); L(f'for {x} in {s} {{',ind); one(e,x,ind+1); L('}',ind)
            elif c<.75: p.loops.append([h+f'each {z} in {s}[{x}:]: {PRED[e]}({z}, a)']); L(f'for {x} in 0 ..< len({s}) {{',ind); one(e,f'{s}[{x}{" - 1" if bad else ""}]',ind+1); L('}',ind)
            elif c<.9 or t!='U': p.loops.append([h+f'each {z} in {s}: {PRED[e]}({z}, a)']); L(f'for &{x} in {s} {{',ind); one(e,x,ind+1); L(f'{x} = nil',ind+1); L('}',ind)
            else: one(e,f'{s}[0]',ind); one(e,f'{s}[{0 if bad else 1}]',ind)
            if R.random()<.05: touch(e,f'{s}[0]',ind) if t!='T' else None
            if t=='T': L(f'delete({s}, a)',ind)
            L(f'free({v}, a)',ind)
            if R.random()<.05: touch(t,v,ind)
        elif t=='F': z=new('x'); p.loops.append([f'each {z} in {rest(v,x)}: {leaf(z)}']); L(f'for {x} in {v} {{',ind); L(f'free({x}, a)',ind+1); L('}',ind)
        else:
            s=v+dict(R='',M='.rows',O='.lists')[t]; z,w=new('x'),new('x'); h={'R':f'owns {s} from b and ','M':f'owns {v} from a and ','O':f'owns {v} from a and owns {s} from a and '}[t]; r=f'owns {{}} from a and ' if t=='R' else ''
            if t!='R': L(f'if {v} == nil {{ return{RET} }}',ind)
            p.loops.append([h+f'each {z} in {rest(s,x)}: ({r.format(z)}each {w} in {z}: {leaf(w)})']); p.loops.append([f'{r.format(x)}each {w} in {rest(x,y)}: {leaf(w)}'])
            L(f'for {x} in {s} {{',ind); L(f'for {y} in {x} {{ free({y}, a) }}',ind+1); t=='R' and L(f'delete({x}, a)',ind+1); L('}',ind)
            t=='O' and L(f'delete({s})',ind); L(f'delete({v}, b)' if t=='R' else f'free({v}, a)',ind)
    def build(t,v):  # declares `v` with owned memory
        x=new('i')
        if t=='C': L(f'{v}: ^Link'); p.loops.append([f'chain({v}, a)']); L(f'for _ in 0 ..< 3 {{'); L(f'n := new(Link, a); if n == nil {{ break }}; n.next = {v}; {v} = n',2); L('}'); return
        if t=='F': L(f'{v}: [3]^Leaf' if R.random()<.5 else f'{v} := [3]^Leaf{{{fresh("E")}, {ch("nil",fresh("E"))}, nil}}'); c=R.random(); z=new('x'); c<.5 and (p.loops.append([f'each {z} in {v}{ch("",f"[:{x}]")}: {leaf(z)}']),L(f'for {x} in 0 ..< 3 {{ {v}[{x}] = new(Leaf, a) }}')); return
        if t=='R':
            L(f'{v} := make([][]^Leaf, {ch(2,"k")}, b)'); z=new('x'); w=new('y'); p.loops.append([f'owns {v} from b and each {z} in {v}{ch("",f"[:{x}]")}: (owns {z} from a and each {w} in {z}: {leaf(w)})']); L(f'for {x} in 0 ..< len({v}) {{'); L(f'{v}[{x}] = make([]^Leaf, 2, a)',2); L(f'if len({v}[{x}]) > 1 {{ {v}[{x}][1] = {fresh("E")} }}',2); L('}'); return
        L(f'{v} := new({NESTED[t][1:]}, a)'); L(f'if {v} == nil {{ return{RET} }}')
        if t=='T':
            L(f'{v}.children = make([]^Tree, {ch(1,2,"k")}, a)'); w=new('y'); z=new('x')
            if R.random()<.6: p.loops.append([f'owns {v} from a and owns {v}.children from a and each {z} in {v}.children: tree({z}, a)']); L(f'for &{w} in {v}.children {{'); L(f'{w} = {fresh("T")}',2); L('}')
            else: L(f'if len({v}.children) > 0 {{ {v}.children[0] = {fresh("T")} }}')
        elif t=='U': L(f'{v}.pair = {{{fresh("U")}, {fresh("U")}}}' if R.random()<.5 else f'{v}.pair[{ch(0,1,"k % 2")}] = {fresh("U")}')
        elif t=='O': L(f'{v}.lists = make([dynamic][2]^Leaf, a)'); z=new('x'); w=new('y'); p.loops.append([f'owns {v} from a and owns {v}.lists from a and each {z} in {v}.lists: each {w} in {z}: {leaf(w)}']); L(f'for _ in 0 ..< 2 {{'); L(f'l := [2]^Leaf{{{fresh("E")}, {fresh("E")}}}',2); L(f'if append(&{v}.lists, l) == 0 {{ free(l[0], a); free(l[1], a) }}',2); L('}')
        else: scene(t,v)
    c=R.random()
    if i>=8 and c<.08:  # copies of a small array, its elements are used under both names
        p.role='copy'; p.shape='F'; L('j := k / 2; _ = j'); L(f'v := [3]^Leaf{{new(Leaf, a), new(Leaf, a), {ch("nil","new(Leaf, a)")}}}'); R.random()<.3 and L('if v[0] == nil || v[1] == nil { return }'); L('w := v; _ = w'); gone=set()
        for _ in range(R.randint(3,6)):
            x,n=ch('v','w'),ch(0,0,1,'k % 3'); c=R.random()
            if c<.35: L(f'free({x}[{n}], a)'); R.random()<.7 and L(f'{x}[{n}] = {ch("nil","new(Leaf, a)")}')
            elif c<.5: L(f'{x}[{n}] = nil')
            elif c<.6: L(f'{x}[0], {x}[1] = {x}[1], {x}[0]')
            elif c<.65: L(ch('w = v','v = w'))
            else: L(f'if t := {x}[{n}]; t != nil {{ t.value += 1 }}')
        return p
    if i>=8 and c<.16:  # arrays moved to an arena, memory is from two of them
        p.role='move'; p.shape=''; x,y=ch('a','a','b'),ch('a','a','b'); t=ch('sE','sT','F','dE'); p.params=[('v',t)]; p.ret=t; each=f'each x in v{ch("","","","[:1]" if t!="F" else "[:2]")}: '; RET=' {}'
        own_=lambda al: f'tree(x, {al})' if t=='sT' else ch(f'(x == nil or owns x from {al})',f'leaf(x, {al})'); p.req=[('' if t=='F' else f'owns v from {x} and ')+each+own_(y)]; p.al=(x,y,ch(x,x,x,y)); p.ens=[f'return in {p.al[2]}' if t!='F' else f'each x in return: x in {p.al[2]}']
        n=ch(0,1); c=R.random()
        if t!='F': L(f'if len(v) < 2 {{ return{RET} }}')
        if c<.3 and t!='sT' and t!='F': L(f'free(v[{n}], {y})'); R.random()<.6 and L(f'v[{n}] = nil')
        elif c<.4 and t!='F': L(f'v[{n}] = nil')
        if t=='dE' and R.random()<.4: L('v := v; w := v'); L(ch(f'free(pop(&v), {y})','clear(&v)','pop(&v)')); L('_ = w'); L(f'return {ch("v","v","w")}')
        else: L('return v')
        return p
    if i>=8 and c<.26 and (qs:=[q for q in procs if q.role=='move'][-12:]):
        q=R.choice(qs); t=q.ret; x,y,z=q.al; p.role='moved'; p.shape=''; r=ch(x,y,z); p.arena[r]='borrows'; p.calls.add(q.i); e='Tree' if t=='sT' else 'Leaf'; o=ch(y,y,y,x)
        if t=='F': L(f'v: [3]^Leaf = {{new(Leaf, {o}), new(Leaf, {o}), nil}}')
        else: L(f'v := make({TY[t]}, 2, {x}); if len(v) < 2 {{ return }}'); L(f'v[0] = new({e}, {o}); v[1] = {ch("nil",f"new({e}, {o})")}')
        L(f'r := f{q.i}(v, k, a, b); _ = r'); R.random()<.7 and L(f'free_all({r})'); n=ch(0,1); g='' if t=='F' else f'if len(r) > {n} '; L(f'{g}{{ if t := r[{n}]; t != nil {{ t.value += 1 }} }}'); return p
    t=p.shape=ch(*'CTTTUUUBBRRFFFMMO'); c=R.random(); e=INNER.get(t,'E')
    p.role='eat' if i<8 or c<.14 else 'make' if i<14 or c<.26 else 'change' if c<.44 else 'read' if c<.58 else 'keep' if c<.66 else 'use'
    if i<8: t=p.shape='CTUBRFMO'[i]
    if p.role=='make':
        p.ret=t; RET=' {}' if t in 'FR' else ' nil'; p.ens=[own(t,'return') if t in 'CTUFR' else f'return == nil or {own(t,"return",True)}']; L('j := k / 2; _ = j'); build(t,'v'); R.random()<.5 and scene(t,'v'); L('return v'); return p
    if p.role=='eat':
        v='v'; p.params=[('v',t)]; p.req=[own(t,'v')]; L('j := k / 2; _ = j')
        if t=='F': v='w'; L('w := v')
        R.random()<.15 and scene(t,v); eat(t,v,self_=True); return p
    if p.role=='change':
        p.params=[('v',t)]; L('j := k / 2; _ = j')
        if t=='F': p.req=[own(t,'v')]; p.ret='F'; RET=' {}'; p.ens=[own(t,'return')]; L('w := v'); [scene(t,'w') for _ in range(ch(1,2))]; L('return w'); return p
        p.bor=[own(t,'v')]; [scene(t,'v') for _ in range(ch(1,1,2))]; return p
    if p.role=='read':
        p.params=[('v',t)]; L('j := k / 2; _ = j'); owned=R.random()<.4 and t!='F'
        if owned: p.bor=[own(t,'v')]
        if t!='C' and R.random()<.7:
            p.ret=e; p.ens=['return via v']; L(f'if {guard(t,"v")} {{ return {place(t,"v")} }}'); L('return nil')
        elif not owned and t in 'TUB':
            x=new('l'); p.calls|=set(); L('if v == nil { return }'); L(f'for {x} in v.{dict(T="children",U="pair",B="buckets")[t]} {{'); p.loops.append(['v via v']); qs=pool('read',e); q=R.choice([q for q in qs if not q.bor] or [None])
            if q: p.calls.add(q.i); L(('_ = ' if q.ret else '')+f'f{q.i}({x}, k, a, b)',2)
            touch(e,x,2); L('}')
        else: touch(t,'v',1)
        return p
    if p.role=='keep':
        p.params=[('v',t)]; p.req=[own(t,'v') if R.random()<.9 else own(t,'v').replace('v from a','v from b')]; p.ret=ch(t,t,e) if t!='C' else t; RET=' {}' if p.ret in 'FR' else ' nil'; L('j := k / 2; _ = j'); w='v'
        if t=='F': L('w := v'); w='w'
        R.random()<.3 and scene(t,w); p.ens=['return in a'] if p.ret!='F' else ['each x in return: x in a']
        if t=='R': p.req=[p.req[0].replace('from b','from a').replace('b)','a)')]
        if p.ret==t: L(f'return {w}')
        else: L(f'if {guard(t,w)} {{ return {place(t,w)} }}'); L(f'return{RET}')
        return p
    if R.random()<.25: p.arena['a']='borrows'
    L('j := k / 2; _ = j'); qs=pool('make',t); outs=[]
    if qs and R.random()<.7: q=R.choice(qs); p.calls.add(q.i); L(f'v := f{q.i}(k, a, b)'); t not in 'FR' and R.random()<.9 and L('if v == nil { return }')
    else: build(t,'v')
    for _ in range(ch(1,2,3,4)):
        c=R.random()
        if c<.3 and pool('change',t):
            q=R.choice(pool('change',t)); p.calls.add(q.i); L(f'{"v = " if t=="F" else ""}f{q.i}(v, k, a, b)')
        elif c<.6 and pool('read',t):
            q=R.choice(pool('read',t)); p.calls.add(q.i)
            if q.ret: o=new('r'); L(f'{o} := f{q.i}(v, k, a, b); _ = {o}'); outs.append((q.ret,o))
            else: L(f'f{q.i}(v, k, a, b)')
        elif c<.7 and t!='C': o=new('r'); L(f'{o}: {NESTED[e]}; if {guard(t,"v")} {{ {o} = {place(t,"v")} }}'); outs.append((e,o))
        elif c<.75 and p.arena: L('free_all(a)')
        else: scene(t,'v')
        if outs and R.random()<.5: touch(*R.choice(outs),1)
    c=R.random()
    if c<.2 and pool('keep',t) and t!='R':
        q=R.choice(pool('keep',t)); p.calls.add(q.i); o=new('r'); L(f'{o} := f{q.i}(v, k, a, b); _ = {o}'); outs.append((q.ret,o)); R.random()<.3 and p.arena and L('free_all(a)'); touch(q.ret,o,1)
    elif c<.8 and pool('eat',t): q=R.choice(pool('eat',t)); p.calls.add(q.i); L(f'f{q.i}(v, k, a, b)')
    elif c<.95: eat(t,'v')
    if R.random()<.15: touch(t,'v',1) if R.random()<.5 else scene(t,'v')
    if outs and R.random()<.25: touch(*R.choice(outs),1)
    return p
def gen_lent(i):  # slots and leaves, leaves are always from `a`, arrays from `b`, variables are written like in `gen_variables`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.n=0; p.lines=[]; p.ret=None; p.kind=None
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    def leaf(x): return ch(f'({x} == nil or owns {x} from a)',f'leaf({x}, a)')
    def each(v,e,part=''): x=new('x'); return f'each {x} in {v}{part}: {leaf(x+".n" if e=="S" else x)}'
    def one(x): return ch(f'owns {x} and {leaf(x+".n")}',f'slot({x}, a)')
    def change(x,ind=1):  # of the leaf in the place
        c=R.random()
        if c<.45: L(f'free({x}, a)',ind); c=R.random(); L(f'{x} = nil',ind) if c<.5 else L(f'{x} = new(Leaf, a)',ind) if c<.95 else 0
        elif c<.6: o=new('o'); L(f'{o} := {x}; {x} = nil; free({o}, a)',ind)
        elif c<.75: L(f'if {x} == nil {{ {x} = new(Leaf, a) }}',ind)
        elif c<.9: touch(x,ind)
        else: L(f'{x} = nil',ind)
    def touch(x,ind=1): t=new('t'); L(f'if {t} := {x}; {t} != nil {{ {t}.value += 1 }}',ind)
    def pool(*kinds): return [q for q in procs if q.kind in kinds][-25:]
    KINDS=['change','take','clear','bare','get','two','part','eat','parts','with','live','empty','leaves','hold','holds','reset']
    c=R.random(); p.kind=KINDS[i] if i<len(KINDS) else ch(*KINDS) if c<.3 else 'whole' if c<.5 else 'use'
    if p.kind in ('change','take','clear','bare','get'):
        p.params=[('s','P')]
        if p.kind=='change': p.bor=[one('s')]; change('s.n'); R.random()<.3 and change('s.n')
        elif p.kind=='take': p.req=[one('s')]; L('free(s.n, a)')
        elif p.kind=='clear': p.req=[one('s')]; p.ens=['owns s and s.n == nil']; L('free(s.n, a); s.n = nil')
        elif p.kind=='bare': p.bor=['owns s']; L(ch('s.n = nil','s.value = 5','s^ = {}'))
        else: p.ret='E'; p.ens=['return via s']; L('return s.n')
        return p
    if p.kind=='two': p.params=[('s','P'),('t','P')]; p.bor=[one('s')+' and '+one('t')]; L(ch('s^, t^ = t^, s^','s.n, t.n = t.n, s.n')); change('s.n') if R.random()<.5 else change('t.n'); return p
    if p.kind in ('part','eat'):
        p.params=[('xs','sS')]; (p.bor if p.kind=='part' else p.req).append('owns xs and '+each('xs','S')); low=ch(0,0,1)
        if p.kind=='eat':
            if R.random()<.5: p.req=[]; p.req=['owns xs and '+each('xs','S')]; p.ens=['owns xs']
            x=new('e'); p.loops.append([f'owns xs and {each("xs","S",f"[index({x}):]")}']); L(f'for {x} in xs {{ free({x}.n, a) }}'); return p
        L(f'if len(xs) > {low} {{'); change(f'xs[{ch(low,f"len(xs) - {low+1}")}].n',2); L('}')
        if R.random()<.3: L('if len(xs) > 1 { m := len(xs) / 2; xs[0], xs[m] = xs[m], xs[0]'+(f'; f{i}(xs[:m], k, a, b); f{i}(xs[{ch("m","m","m + 1")}:], k, a, b)' if R.random()<.7 else '')+' }'); p.calls|={i} if f'f{i}(' in p.lines[-1] else set()
        return p
    if p.kind=='parts': p.params=[('xs','sS'),('ys','sS')]; p.bor=['owns xs and owns ys and '+each('xs','S')+' and '+each('ys','S')]; L('if len(xs) > 0 && len(ys) > 0 {'); L('xs[0], ys[0] = ys[0], xs[0]',2); change(ch('xs[0].n','ys[len(ys) - 1].n'),2); L('}'); return p
    if p.kind=='with': p.params=[('s','P'),('xs','sS')]; p.bor=[one('s')]; change('s.n'); L('if len(xs) > 0 {'); touch('xs[0].n',2); L('}'); change('s.n'); return p
    if p.kind=='live': p.params=[('xs','sS')]; p.ens=['return via xs']; p.ret=ch('E','P'); L('if len(xs) == 0 { return nil }'); L(f'return {"&" if p.ret=="P" else ""}xs[{ch("0","len(xs) - 1")}]{".n" if p.ret=="E" else ""}'); return p
    if p.kind=='empty': p.params=[('xs','sS'),('q','E')]; p.req=['owns xs and (q == nil or owns q from a)']; L('if xs != nil && len(xs) == 0 { free(q, a) }' if R.random()<.7 else 'if len(xs) == 0 { free(q, a); return }'); L('free(q, a)'); return p
    if p.kind=='leaves':
        p.params=[('xs','sE')]; p.bor=['owns xs and '+each('xs','E')]; L('if len(xs) > 1 {'); change(f'xs[{ch(0,1,"len(xs) - 1")}]',2); L('xs[0], xs[1] = xs[1], xs[0]',2); L('}'); return p
    if p.kind=='hold': p.params=[('s','P')]; p.req=[one('s')]; p.ret='P'; p.ens=['owns return and '+leaf('return.n')]; L('return s'); return p  # the caller doesn't know that it's the same
    if p.kind=='reset': p.params=[('s','P')]; p.req=['owns s']; p.ret='P'; p.ens=['owns return and return.n == nil']; L('s.n = nil; return s'); return p
    if p.kind=='holds': p.params=[('xs','sS')]; p.req=['owns xs and '+each('xs','S')]; p.ret='sS'; p.ens=['owns return and '+each('return','S')]; L('return xs'); return p
    # Others work with a whole array.
    e=p.elem=ch('S','S','S','S','E'); t=p.shape=ch('s','d','F') if e=='E' else ch('s','s','d','K','F'); z='.n' if e=='S' else ''
    if p.kind=='whole':
        t=p.shape=ch('s','d','K') if e=='S' else 's'; p.params=[('v',{'s':'s'+e,'d':'pS','K':'K'}[t])]; v={'s':'v','d':'v','K':'v.slots'}[t]; V=v+'^' if t=='d' else v
        p.own=('owns v and ' if t!='s' else '')+(f'owns {V} and ' if t!='K' else '')+each(V,e); own=lambda: re.sub(r'\bx\d+\b',new('x'),p.own); p.bor=[own()]; L(f'if len({v}) < 3 {{ return }}')
    else:
        T='Slot' if e=='S' else '^Leaf'; v=V={'s':'v','d':'v','K':'r.slots','F':'<w>'}[t]
        if t in 'sd': L(f'v := make([{"" if t=="s" else "dynamic"}]{T}, {ch(3,3,"k")}, b)'); L('if len(v) < 3 { return }' if R.random()<.97 else 'if len(v) < 2 { return }')
        elif t=='K': L('r := new(Rack, b)'); L('if r == nil { return }')
        else: L(f'<@w: [4]{T}><!w: [4]{T}>')
        own=lambda: {'s':'owns v from b and ','d':'owns v from b and ','K':'owns r from b and ','F':''}[t]+each(V.strip('<>'),e)
        for n in (0,1,2):
            if R.random()<.7: L(f'{v}[{n}]{z} = new(Leaf, a)')
        if R.random()<.15: p.arena['a']='borrows'
    L('j := k % 3; _ = j'); names=[]
    def index(): return ch('0','0','1','2','j',f'len({v}) - 1')
    def element():
        ps=[n for n,c in names if c=='P']
        if ps and R.random()<.4: return R.choice(ps)
        x=f'&{v}[{index()}]' if R.random()<.8 else f'&{v}[{ch(0,1)}:][{ch(0,1)}]'
        if R.random()<.3: o=new('p'); L(f'{o} := {x}; _ = {o}',ind_[0]); names.append((o,'P')); return o
        return x
    def part():
        ps=[n for n,c in names if c=='s']
        if ps and R.random()<.3: n=R.choice(ps); return n if R.random()<.6 else f'{n}[:0]'
        lo,hi=ch('','','1','j','2'),ch('','','1','2','j','0',f'len({v})')
        if lo in ('1','2') and hi and hi in '012' and hi<lo: hi=''
        if lo=='j' and hi: hi='j + 1' if R.random()<.5 else ''
        if lo in ('1','2') and hi=='j': hi=''
        x=f'{v}[{lo}:{hi}]'
        if R.random()<.3: o=new('s'); L(f'{o} := {x}; _ = {o}',ind_[0]); names.append((o,'s')); return o
        return x
    def split():  # two parts which mostly don't overlap
        m=ch('1','2','j'); x,y=f'{v}[:{m}]',f'{v}[{m if R.random()<.85 else ch("0","1")}:]'; return (x,y) if R.random()<.5 else (y,x)
    ind_=[1]; outs=[]
    def step(ind=1):
        ind_[0]=ind; c=R.random(); kinds=['change','change','take','clear','bare','get','two','part','part','eat','parts','with','live'] if e=='S' else ['leaves']
        if c<.62 and (qs:=pool(ch(*kinds))):
            q=R.choice(qs); p.calls.add(q.i); n=len(names)
            if q.kind in ('change','take','clear','bare','get'): args=element()
            elif q.kind=='two': x=element(); y=element(); args=f'{x}, {y}' if R.random()<.5 else ch(f'&{v}[0], &{v}[1]',f'&{v}[2], &{v}[j / 2]',f'&{v}[1], &{v}[j]')
            elif q.kind=='parts': args=', '.join(split()) if R.random()<.8 else f'{part()}, {part()}'
            elif q.kind=='with': m=ch('0','1','2','j'); args=ch(f'&{v}[{m}], {v}[:{m}]',f'&{v}[{m}], {v}[{m} + 1:]',f'&{v}[{m}], {v}[{m}:]')
            else: args=part()
            g=f'f{q.i}({args}, k, a, b)'
            if q.ret: o=new('r'); L(f'{o} := {g}; _ = {o}',ind); ind==1 and outs.append((q.ret,o))
            else: L(g,ind)
            if q.kind in ('take','eat') and R.random()<.5 and q.kind=='take' and args.startswith('&'): touch(f'{v}[{index()}]{z}',ind)
            if ind>1: del names[n:]
        elif c<.72: touch(f'{v}[{index()}]{z}',ind)
        elif c<.8: change(f'{v}[{index()}]{z}',ind)
        elif c<.84 and names:
            n,kind=R.choice(names)
            if kind=='P': touch(f'{n}.n',ind) if R.random()<.7 else change(f'{n}.n',ind)
            else: L(f'if len({n}) > 0 {{',ind); touch(f'{n}[0]{z}',ind+1); L('}',ind)
        elif c<.87 and outs: n,o=R.choice(outs); touch(o if n=='E' else f'({o} if {o} != nil else &Slot{{}}).n',ind) if n=='E' else L(f'if {o} != nil {{ {o}.value += 1 }}',ind)
        elif c<.9: L(f'{v}[0], {v}[{index()}] = {v}[{index()}], {v}[0]' if R.random()<.3 else f'{v}[0], {v}[1] = {v}[1], {v}[0]',ind)
        elif c<.94 and t=='d':
            Q='v' if p.kind=='whole' else '&v'; L(ch(f'append({Q}, {"Slot{}" if e=="S" else "nil"})',f'ordered_remove({Q}, 0)' if R.random()<.1 else f'free({v}[0]{z}, a); ordered_remove({Q}, 0)',f'free(pop({Q}){z}, a)')+f'; if len({v}) < 3 {{ return }}' if p.kind=='whole' or R.random()<.05 else f'append({Q}, {"Slot{}" if e=="S" else "nil"})',ind)
        elif c<.96 and t=='F' and e=='E': o=new('w'); L(f'{o} := {v}; _ = {o}',ind); touch(f'{o}[{index()}]',ind)
        elif c<.97 and p.arena: L('free_all(a)',ind)
    if p.kind=='use' and R.random()<.3 and all(pool(x) for x in ('reset','eat','part','leaves')):  # one slot under two names, a part which is freed next to another one, or a copy of a changed array
        def call(kind,args): q=R.choice(pool(kind)); p.calls.add(q.i); return f'f{q.i}({args}, k, a, b)'
        x,y=ch(0,1,2),ch(0,1,2); u=R.random()
        if e=='E':
            if t!='F': L(f'o := {v}[{x}]; _ = o')
            else: L(f'o := {v}; _ = o')
            L(call('leaves',f'{v}[{ch("",1)}:{ch("",2)}]')); R.random()<.8 and touch(f'{v}[{ch(1,1,y)}]'); g='o' if t!='F' else f'o[{x}]'; lose=ch(g,g,f'{v}[{x}]'); L(f'free({lose}, a)'); R.random()<.4 and touch(ch(g,f'{v}[{y}]'))
        elif u<.5:
            L(f'o := {call("reset",f"&{v}[{x}]")}'); w=f'{v}[{y}]'
            if R.random()<.5: L(f'o2 := {call("reset",f"&{v}[{y}]" if y==0 or R.random()<.5 else f"&{v}[1:][{y-1}]")}'); w='o2'
            for z_ in R.sample([w,'o'],2): L(f'{z_}.n = new(Leaf, a)')
            L(f'free(o.n, a); free({w}.n, a)')
        else:
            m=ch(1,2); z_=[f':{m}',f'{m}:']; R.random()<.3 and z_.reverse(); L(call('eat',f'{v}[{z_[0]}]')); L(call('part',f'{v}[{z_[1]}]')); touch(f'{v}[{ch(2,x)}].n'); touch(f'{v}[{ch(0,y)}].n')
        return p
    if p.kind=='use' and e=='S' and R.random()<.4 and pool('hold') and pool('holds'):  # some elements are kept under another name, the array is then used without them
        for _ in range(ch(0,0,1)): step()
        m=ch(0,1,2); q=R.choice(pool('hold')); h=R.choice(pool('holds')); p.calls|={q.i,h.i}; o=new('h'); n=ch('0','1','2','j'); lo=ch('0','1','2','j')
        if t=='F' and R.random()<.5: L('if k == 6 { <w>[0].value = 1 }')
        if R.random()<.5: L(f'{o} := f{q.i}({ch(f"&{v}[{m}]",f"&{v}[{m}]",f"&{v}[1:][{max(m-1,0)}]")}, k, a, b); _ = {o}'); mine=f'{o}.n'
        else: m,z_=R.choice([(0,':1'),(0,':2'),(1,'1:2'),(1,'1:'),(2,'2:'),(0,':')]); L(f'{o} := f{h.i}({v}[{z_}], k, a, b); if len({o}) == 0 {{ return }}'); mine=f'{o}[0].n'
        n=ch(str(m),n)
        for _ in range(ch(1,1,2,3)):
            c=R.random()
            if c<.2: touch(f'{v}[{n}].n')
            elif c<.4: change(f'{v}[{n}].n')
            elif c<.55: o2=new('h'); L(f'{o2} := f{q.i}(&{v}[{n}], k, a, b)'); change(f'{o2}.n') if R.random()<.7 else L(f'_ = {o2}')
            elif c<.7: L(f'free({v}[{n}].n, a); {v}[{n}].n = nil')
            elif c<.8: o2=new('h'); L(f'{o2} := f{h.i}({v}[{lo}:], k, a, b); if len({o2}) > 0 {{ free({o2}[0].n, a); {o2}[0].n = nil }}')
            elif c<.9 and (g:=pool('with')): g=R.choice(g); p.calls.add(g.i); L(f'f{g.i}({ch(o if mine.endswith(f"{o}.n") else f"&{o}[0]",f"&{v}[{n}]")}, {v}[{ch("",":1","1:","2:")}{"" if R.random()<.5 else ":"}:], k, a, b)'.replace('::',':').replace('::',':').replace(':1:',':1').replace('1::','1:'))
            else: step()
            if R.random()<.5: change(mine)
        R.random()<.5 and L(f'free({mine}, a); {mine} = nil')
        if R.random()<.6: L({'s':'delete(v, b)','d':'delete(v)','K':'free(r, b)','F':'_ = k'}[t]); R.random()<.8 and touch(mine)
        if t=='F' and R.random()<.8: L('_ = k')
        return p
    for _ in range(R.randint(1,6)):
        c=R.random()
        if c<.15 and e=='S':
            q=R.choice(pool('change','take','clear','bare','change') or [None])
            if not q: continue
            p.calls.add(q.i); x=new('e'); u=R.random(); rest=f'[index({x}):]' if q.kind in ('take','clear') and R.random()<.8 else ''; V_=V.strip('<>')
            own_=own(); own_=re.sub(r'(each \w+ in )[\w.^]+(?=:)',lambda m: m[1]+V_+rest,own_) if u<.5 else re.sub(r'(each \w+ in )[\w.^]+(?=:)',lambda m: m[1]+V_+rest.replace(f'index({x})',x),own_)
            p.loops.append([own_]); L(f'for &{x} in {V} {{' if u<.5 else f'for {x} in 0 ..< len({v}) {{'); L(f'f{q.i}({"&" if u<.5 else f"&{v}["}{x}{"" if u<.5 else "]"}, k, a, b)',2); R.random()<.15 and step(2); L('}'); names=[]
        elif c<.22: L(f'if k > {ch(1,3)} {{'); step(2); L('}')
        else: step()
    if p.kind=='whole': return p
    c=R.random()
    if c<.1 and pool('empty') and e=='S': q=R.choice(pool('empty')); p.calls.add(q.i); L(f'f{q.i}({v}[{ch(":0",":k % 2","3:")}], new(Leaf, a), k, a, b)')
    if c<.5: p.loops.append([{'s':'owns v from b and ','d':'owns v from b and ','K':'owns r from b and ','F':''}[t]+each(V.strip('<>'),e,'[index(e):]')]); L(f'for e in {v} {{ free(e{z}, a) }}')
    L({'s':'delete(v, b)','d':'delete(v)','K':'free(r, b)','F':'_ = k'}[t])
    if R.random()<.15: L(f'if {names[-1][0]} != nil {{ {names[-1][0]}.value += 1 }}') if names and names[-1][1]=='P' else touch(f'{v}[0]{z}')
    return p
def call_end(l,i):  # index after the call whose name starts at `i`
    depth=0
    for j in range(l.index('(',i),len(l)):
        depth+={'(':1,')':-1}.get(l[j],0)
        if depth==0: return j+1
def add_exits(p):  # rewrites statements to use expressions which leave them or which have two operands
    p.fails=ch(None,'bool','(ok: bool)','(err: runtime.Allocator_Error)','(err: runtime.Allocator_Error)') if p.ret is None else None
    success=None if not p.fails else 'true' if 'bool' in p.fails else 'nil'; is_enum=success=='nil'
    condition=ch('k < 3','k == 2','k != 1','k > 4'); out=[]; pools=[]; defers=[]; depth=0; text='\n'.join(p.lines)
    nodes={n for n,t in p.params if t=='N'}|set(re.findall(r'(\w+)(?: := new\(Node,|: \^Node)',text))|{x for x,i in re.findall(r'(\w+) := f(\d+)\(',text) if BYI(int(i)).ret=='N'}
    def one_of(x,y): return ch(f'{x} if {condition} else {y}',f'{x} if {condition} else {y}',f'({condition}) ? {y} : {x}')
    def scenario(t,x):  # frees the node and uses it under a condition which may exclude it
        c=R.random(); m=f'm{p.n}'; p.n+=1; T=ch('u8','I8','u8','I64','int','u16'); n=ch(0,0,0,0,1)
        free_=f'free({x}, a)'; use=f'{x}.value += 1'
        if c<.5: return [f'{t}{m} := k * {ch(1,64,64,64,-1)}',f'{t}if {ch(f"{T}({m})",f"cast({T}){m}")} == {n} {{ {free_} }}',f'{t}if {m} {ch("!=","!=","!=",">")} {n} {{ {use} }}']
        f=ch('min','max'); return [f'{t}{m} := {f}(k, {ch(1,2,3)}{ch("",", 4")})',f'{t}if {m} {ch("==","<",">")} {ch(1,2,3)} {{ {free_} }}',f'{t}if {ch("k",m)} {ch("==","<",">")} {ch(1,2,3)} {{ {use} }}']
    for l in p.lines:
        for l in l.split('\n'):
            if not l.strip(): out.append(l); continue
            t=re.match(r'\t*',l)[0]; closes=l.strip().startswith('}'); depth=len(t)
            while pools and pools[-1][1]>depth: pools.pop()
            while defers and (defers[-1]>depth or defers[-1]==depth and not closes): defers.pop()
            in_defer=bool(defers) or 'defer' in l; names=[x for x,_ in pools]; before=out[-1].strip() if out else ''
            is_place=l.strip() and not re.match(r'\s*(case|\}|else)',l) and not re.search(r'(^|\s)(break|continue|return|fallthrough)\b[^}]*$',before) and not re.match(r'(\w+: )?switch',before)
            if is_place and not in_defer and p.fails and R.random()<.08: out.append(f'{t}({"k != "+str(R.randrange(6))}) or_return' if not is_enum else f'{t}(runtime.Allocator_Error.None if k != {R.randrange(6)} else .Out_Of_Memory) or_return')
            if is_place and names and not in_defer and R.random()<.12: out+=scenario(t,R.choice(names))
            if p.fails:
                l=re.sub(r'\breturn(?=\s*(\}|;|$))','return '+success,l)
                if not in_defer and is_enum and R.random()<.7: l=re.sub(r'(:= )(new\(\w+, a\)|make\([^;]*, a\))(?=;|$)',r'\1\2 or_return',l)
                m=re.fullmatch(r'(\t*)if ([^{;]+) \{ return true \}',l)
                if m and not in_defer and R.random()<.7: l=f'{t}(!({m[2]})) or_return'  # fails instead of a success
            m=re.fullmatch(r'(\t*)if ([^{;]+) \{ (break|continue) \}(.*)',l)
            if m and not in_defer and R.random()<.7: l=f'{t}(!({m[2]})) or_{m[3]}{m[4]}'
            if names:
                if R.random()<.4: l=re.sub(r'\bfree\((\w+), a\)',lambda m: f'free({one_of(m[1],R.choice(names+["nil"]))}, a)' if m[1] in names else m[0],l)
                m=re.fullmatch(r'(\t*)([\w.\[\]^<>]+\.(?:next|other)) = ([^;{}]+)',l)
                if m and R.random()<.4: l=f'{t}{m[2]} = {one_of(m[3],R.choice(names+["nil"]))}'
                if R.random()<.3: l=re.sub(r'(?<=[(] )?\b(f\d+\()(\w+)(?=,)',lambda m: m[1]+one_of(m[2],R.choice(names)) if m[2] in names else m[0],l)
            if R.random()<.5: l=re.sub(r'\[k\]',ch('[min(k, 1)]','[int(u8(k))]','[max(k, 1) - 1]'),l)
            if R.random()<.5: l=re.sub(r'\b(\w+\.value)( != 1)',ch(r'I64(\1)\2',r'u8(\1)\2',r'min(\1, 5)\2',r'max(\1, 0)\2'),l)
            i=0
            while m:=re.search(r'(^\t*|[{;] |defer )(f(\d+)\()',l[i:]):
                q=next((q for q in procs if q.i==int(m[3])),None); start=i+m.start(2); end=call_end(l,start)
                if q and q.fails:
                    if p.fails and is_enum==('Error' in q.fails) and not in_defer and R.random()<.6: l=l[:end]+' or_return'+l[end:]
                    else: l=l[:start]+'_ = '+l[start:]; end+=4
                i=end
            out.append(l)
            if m:=re.match(r'\t*if (\w+) == nil \{ return',l) or re.match(r'\t*\(!\((\w+) == nil\)\) or_(?:return|break)',l): m[1] in nodes and pools.append((m[1],depth))
            elif m:=re.match(r'\t*(\w+) := new\(Node, a\) or_return',l): pools.append((m[1],depth))
            if re.match(r'\t*defer .*\{$',l): defers.append(depth)
            if names and not in_defer and re.match(r'\t*free\(',l) and R.random()<.3: out.append(f'{t}({one_of(R.choice(names),R.choice(names))}).value += 1')
            if p.fails and p.fails!='bool' and pools and not in_defer and depth==1 and mode=='tiny' and p.kind=='C' and R.random()<.06: out.append(f'{t}defer if {"!ok" if not is_enum else "err != nil"} {{ free({pools[-1][0]}, a) }}')
    if p.fails: out.append(f'\treturn {success}')
    p.lines=out
def use_context(p):  # replaces allocators by those from `context`
    p.style={al:ch('param','default','context','context') for al in 'ab'}; rate=ch(0,0,.1,.3)
    def replace(s):
        def one(m):
            al=m[0]
            if p.style[al]=='context': return CTX[al if R.random()>=rate/3 else ch('a','b')]
            return CTX[ch('a','a','b')] if R.random()<rate else al
        return re.sub(r'(?<![\w."])[ab](?![\w"])',one,s)
    out=[]; changed={}
    if R.random()<.3:  # `context` is changed at the beginning
        for x in ch('a','b','ab'): changed[x]=CTX[x]
        p.lines=[re.sub(r'(?<![\w."])[ab](?![\w"])',lambda m: changed.get(m[0],m[0]) if R.random()<.7 else m[0],l) for l in p.lines]
    p.lines=[f'\t{x} = {al}' for al,x in changed.items() if p.style[al]!='context' or R.random()<.1]+p.lines
    if R.random()<.25:
        places=[i for i,l in enumerate(p.lines) if re.match(r'\t[^\t}]',l) and not re.match(r'\tcase\b',l)]; i=R.choice(places or [0]); x,y=ch(*CTX.values()),ch('a','b',*CTX.values())
        j=ch(i,i+1,i+2,len(p.lines))
        if j in places and '{' not in ''.join(p.lines[i:j]) and ':=' not in ''.join(p.lines[i:j]) and ': ' not in ''.join(p.lines[i:j]): p.lines[i:j]=['\t{',f'\t\t{x} = {y}']+['\t'+l for l in p.lines[i:j]]+['\t}']
        else: p.lines.insert(i,f'\t{x} = {y}')
    for l in map(replace,p.lines):
        i=0
        while m:=re.search(r'\bf(\d+)\(',l[i:]):
            start=i+m.end(); end=call_end(l,i+m.start())-1; args,x,y=l[start:end].rsplit(', ',2); style=BYI(int(m[1])).style; is_named=False
            for al,e in (('a',x),('b',y)):
                if style[al]=='context' or style[al]=='default' and e==CTX[al] and R.random()<.8: is_named=True; continue
                args+=f', {al} = {e}' if is_named else f', {e}'
            l=l[:start]+args+l[end:]; i=start
        out.append(l)
    p.lines=out; p.arena_list=[(k,replace(al)) for al,k in p.arena.items()]
    if len({x for _,x in p.arena_list})<len(p.arena_list): p.arena_list=p.arena_list[:1]
    for name in ('req','ens','bor'):
        if hasattr(p,name): setattr(p,name,[replace(x) for x in getattr(p,name)])
    p.loops=[[replace(x) for x in inv] for inv in p.loops]
    for x in CTX.values():
        if R.random()<.3: p.req.append(f'nil in {x}')
def gen_context(i):  # short procedures which mostly use the right allocator, `now` says which one `context` has
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.arena_list=[]; p.loops=[]; p.n=0; p.lines=[]; p.ret=None
    p.kind='K'; p.style={al:ch('param','default','context','context') for al in 'ab'}; X=list(CTX.values())
    own=[al for al in 'ab' if p.style[al]!='context']; names=own+X; now={x:x for x in X}; owned=[]
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def text(value,now): # an expression with the value
        c=[x for x in own if x==value]+[x for x in X if now[x]==value]; return R.choice(c) if c and R.random()<.93 else R.choice(names)
    def value(x,now): return now.get(x,x)
    def allocated(e,x): return f'{e})' if x=='context.allocator' and R.random()<.8 else f'{e}, {x})'
    def call(q,first,now):
        args=[first] if first else []; args.append('k'); named=False; got=dict(now)
        for al in 'ab':
            if q.style[al]=='context': continue
            if q.style[al]=='default' and R.random()<.5: named=True; got[al]=now[CTX[al]]; continue
            x=R.choice(names); got[al]=value(x,now); args.append(f'{al} = {x}' if named else x)
        p.calls.add(q.i); return f'f{q.i}({", ".join(args)})',lambda x: got[x]
    def pool(role): return [q for q in procs if getattr(q,'role',None)==role][-12:]
    c=R.random(); p.role=ch('make','drop','reset') if c<.45 else 'use'
    if p.role!='use' and R.random()<.25:  # changes `context` before anything else
        x,y=ch(*X),R.choice(names); L(f'{x} = {y}'); now[x]=y
    if p.role=='make':
        v=R.choice(names); p.ret='N'; e=allocated('new(Node',text(v,now)); L(f'return {e}'); p.ens.append(ch(f'return == nil or owns return from {v}',f'return == nil or owns return from {v}',f'return in {v}')); p.result=(v,' in ' not in p.ens[0]); return p
    if p.role=='drop':
        v=R.choice(names); p.params=[('n','N')]; p.req.append(f'owns n from {v}'); L('n.value += 1'); L(allocated('free(n',text(v,now))); p.taken=v; return p
    if p.role=='reset' or R.random()<.6:
        for x in R.sample(names,ch(1,1,2)): p.arena_list.append((ch('borrows','borrows','borrows','requires') if p.role=='reset' else 'borrows',x)); owned.append(x)
    for x in X:
        if x not in owned and R.random()<.45: p.req.append(f'nil in {x}')
    def block(ind,n,now,vs,changed):
        vs=list(vs); saved=dict(now); deferred=False
        for _ in range(n):
            c=R.random(); live=[v for v in vs if v[2]]
            if c<.34 or not live:
                p.n+=1; v=f'n{p.n}'; qs=pool('make')
                if qs and R.random()<.5:
                    q=R.choice(qs); e,f=call(q,None,now); s,is_owned=f(q.result[0]),q.result[1]
                else: x=R.choice(names); s,is_owned=value(x,now),True; e=allocated('new(Node',x)
                L(f'{v} := {e}',ind); L(f'if {v} == nil {{ return }}',ind); vs.append([v,s,True,is_owned])
            elif c<.48:
                if deferred and changed: continue
                x,y=ch(*X),R.choice(names); L(f'{x} = {y}',ind); now[x]=value(y,now); changed=True
            elif c<.58:
                v=R.choice(live); L(f'defer {allocated(f"free({v[0]}",text(v[1],now))}',ind); deferred=deferred or changed; R.random()<.9 and v.__setitem__(2,False)
                if R.random()<.25 and not changed:  # wrong, if the deferred statement used the new allocator
                    p.lines.pop(); L(f'defer free({v[0]})',ind); y=text(v[1],{x:'' for x in X}); L(f'context.allocator = {y}',ind); now['context.allocator']=value(y,now); changed=True
            elif c<.7:
                v=R.choice(live); qs=[q for q in pool('drop')]
                if qs and R.random()<.5: e,f=call(R.choice(qs),v[0],now); L(e,ind)
                else: L(allocated(f'free({v[0]}',text(v[1],now)),ind)
                if R.random()<.9: v[2]=False
            elif c<.82:
                qs=pool('reset'); x=R.choice(owned) if owned else None
                if qs and R.random()<.6: q=R.choice(qs); e,f=call(q,None,now); L(e,ind); gone=[f(y) for _,y in q.arena_list]
                elif x: L(f'free_all({text(x,now)})',ind); gone=[x]
                else: continue
                for v in vs:
                    if v[1] in gone and R.random()<.85: v[2]=False
            elif c<.92 and ind<3:
                L(ch('{','if k > 2 {','for _ in 0 ..< 2 {'),ind)
                if p.lines[-1].strip().startswith('for'): p.loops.append([f'arena({x})' for x in owned if R.random()<.7])
                block(ind+1,ch(1,2,3),now,[] if 'for' in p.lines[-1] else vs,False); L('}',ind); inner=block.last
                if live and R.random()<.3: v=R.choice(live); L(allocated(f'free({v[0]}',text(v[1],inner)),ind); v[2]=False  # as if the change was still valid
            for v in vs:
                if v[2] and R.random()<.4: L(f'{v[0]}.value += 1',ind)
        for v in vs:
            if v[2] and v[3] and R.random()<.3: L(allocated(f'free({v[0]}',text(v[1],now)),ind); v[2]=False
        block.last=dict(now); now.update(saved)
    block(1,R.randint(2,7),now,[],False); return p
def driver(p):  # calls the procedure with allocators which its contract allows
    text=proof(p).split('    loop ')[0]; arenas=[x for _,x in p.arena_list]; names=[al for al in 'ab' if p.style[al]!='context']+list(CTX.values()); s=''
    for _ in range(3):
        ids=R.sample([1,2,4,5],4); own=dict(zip(arenas,ids)); rest=ids[len(own):]; al={}
        for x in names: al[x]=own[x] if x in own else R.choice(ids if x in CTX.values() and arenas and x not in text else rest)
        args=''.join(f', {x} = {{page_allocator, rawptr(uintptr({al[x]}))}}' for x in 'ab' if x in al)
        s+=f'\tif k % 3 == {_} {{ '+''.join(f'{x} = {{page_allocator, rawptr(uintptr({al[x]}))}}; ' for x in CTX.values())+f'f{p.i}(k{args}) }}\n'
    return f'd{p.i} :: proc(k: int, a, b: Allocator) {{\n{s}}}\n'
generics=set()
def make_generic(p):  # adds the parameter `e: $E`, which is a number or a string, callers choose it in `src`
    generics.add(p.i)
    for _ in range(ch(1,1,2)):
        places=[i for i,l in enumerate(p.lines) if re.match(r'\t[^\t}]',l) and l.count('{')==l.count('}') and ':=' not in l.split('{')[0] and not re.search('return|break|continue|when ',l)]
        if places:
            i=R.choice(places); l=p.lines[i].strip(); other=ch('','',p.lines[R.choice([j for j in places if j<=i])].strip()); x,y=ch((l,other),(other,l))
            p.lines[i]=f'\twhen size_of(E) == 16 {{ {x} }} else {{ {y} }}'
    v='p0' if p.params and p.params[0][1]=='N' else None if p.params else 'n0'
    if v and R.random()<.5:
        places=[i for i,l in enumerate(p.lines) if re.match(r'\t[^\t}]',l) and i>1]
        if places: p.lines.insert(R.choice(places),f'\twhen size_of(E) == 16 {{ if {v} != nil {{ {v}.name = e }} }}')
    if v and R.random()<.4:  # mostly wrong
        places=[i for i,l in enumerate(p.lines) if re.match(r'\t[^\t}]',l) and i>1]
        if places: x,y=ch((f'free({v}, a)',f'{v}.value = 1'),('',f'free({v}, a)'),(f'{v}.name = ""',f'free({v}, a)')); p.lines.insert(ch(places[-1],R.choice(places)),f'\twhen size_of(E) == 16 {{ if {v} != nil {{ {x} }} }} else {{ if {v} != nil {{ {y} }} }}')
    if R.random()<.7: p.req.append('e in a')
def use_items(p):  # every procedure with parameters or a result is generic, others choose `V`
    is_generic=bool(p.params or p.ret); p.type='V' if is_generic else ch('int','string','Word','Word')
    def choose(x,y):
        z=re.sub(r'item = (?!.*\.item$)(.*)',lambda m: ch(f'item.s = {m[1]}',f'item = {{s = {m[1]}}}',f'item.t[k % 2] = {m[1]}'),x); z=re.sub(r'item, b',lambda m: ch('item.s, b','item.t[k % 2], b'),z)
        return f'when V == string {{ {x} }} else when V == Word {{ {z} }} else {{ {y} }}' if is_generic else {'string':x,'Word':z,'int':y}[p.type]
    v='p0' if p.params and p.params[0][1]=='N' else None if p.params else 'n0'
    for _ in range(ch(1,2,2,3) if v else 0):
        places=[i for i,l in enumerate(p.lines) if re.match(r'\t[^\t}]',l) and i>1]
        if not places: break
        c=R.random(); w=ch(v,v,f'{v}.next',f'{v}.other')
        x,y=('V_.item = '+ch('""','"i"','strings.clone("i", a)','strings.clone("i", a)','V_.name'),'V_.item = k') if c<.45 else ('_ = strings.clone(V_.item, b)','V_.item += 1') if c<.85 else ch((f'free(V_, a)','V_.value = 1'),('V_.value = 1','free(V_, a)'))
        if c<.15: x=y=f'V_.item = {ch(*[n for n,t in p.params if t=="N"])}.item' if p.params else 'V_.item = n0.item'  # the same for all types
        p.lines.insert(R.choice(places),f'\tif {w} != nil {{ '+choose(x,y).replace('V_',w)+' }')
    if v and is_generic and R.random()<.25:  # wrong only for one of the types
        x,y=ch((f'free({v}, a); {v}.value = 1',''),('',f'free({v}, a); {v}.value = 1')); p.lines.insert(len(p.lines)-bool(re.match(r'\treturn\b',p.lines[-1])),f'\tif {v} != nil {{ {choose(x,y)} }}')
def gen_words(i):  # strings in structures which are passed by value, `in` is often about the wrong allocator
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.lines=[]; p.ret=None
    L=lambda x: p.lines.append(chr(9)+x)
    def change(w,al):
        x=ch(f'strings.clone("c", {al})',f'strings.clone("c", {al})',f'strings.clone("c", {al})','"l"',f'{w}.s',f'{w}.t[1]'); L(ch(f'{w}.s = {x}',f'{w}.t[0] = {x}',f'{w}.t[1] = {x}',f'{w} = {{s = {x}}}',f'{w}.t = {{{x}, {w}.s}}'))
    def read(w): L(f'_ = strings.clone({w}.{ch("s","s","t[0]","t[1]","t[k % 2]")}, b)')
    makers=[q for q in procs if q.kind=='W']; users=[q for q in procs if q.kind=='w']
    p.kind=ch('W','w') if not makers or not users else ch('W','w','D','D','D')
    al=ch('a','a','a','b')
    if p.kind=='W':
        p.ret='w'; L('w: Word')
        for _ in range(R.randint(1,3)): change('w',al if R.random()<.85 else ch('a','b'))
        L('return w'); p.ens.append(f'return in {al}')
    elif p.kind=='w':
        p.ret='w'; p.params=[('p0','w')]; w='p0'
        if R.random()<.7: p.req.append(f'p0 in {al}')
        if R.random()<.5: read('p0')
        if R.random()<.5: w='w'; L('w := p0'); change('w',al)
        L(f'return {w}'); p.ens.append(ch(f'return in {al}',f'return in {al}',f'return in {ch("a","b")}','live return from p0'))
    else:
        p.arena={ch('a','a','b'):'borrows'}; ws=[]
        for j in range(R.randint(1,3)):
            q=R.choice(users) if ws and R.random()<.7 else R.choice(makers); p.calls.add(q.i)
            L(f'w{j} := f{q.i}({R.choice(ws)+", " if q.params else ""}k, a, b)'); ws.append(f'w{j}')
        for _ in range(R.randint(1,3)): ch(lambda: L(f'free_all({R.choice(list(p.arena))})'),lambda: read(R.choice(ws)),lambda: change(R.choice(ws),'a'),lambda: L(f'delete({R.choice(ws)}.s, a)'))()
        read(R.choice(ws)); read(R.choice(ws))
    return p
def generic_args(p,l):
    i=0
    while m:=re.search(r'\bf(\d+)\(',l[i:]):
        start=i+m.end()
        if int(m[1]) in generics:
            end=call_end(l,i+m.start())-1; S=random.Random(f'{seed} {p.i} {l}'); names=re.findall(r'\bn\d\b',l) if ':=' not in l else []
            l=l[:end]+', '+S.choice(['1','k','"x"']+[f'{n}.name' for n in names]+['strings.clone("e", a)'])+l[end:]
        i=start
    return l
def src(p,run=False):
    if mode=='numbers': return src_numbers(p,run)
    if mode=='bounds': return f'f{p.i} :: proc(xs: []int, ys: ^[6]int, i, j: int, u: uint, b: u8) -> (r: int, ok: bool) {p.tag}{{\n'+'\n'.join(p.lines)+'\n}\n'
    if opt.mode=='generics':
        lines='\n'.join(generic_args(p,l) for l in p.lines); is_first=True; ps=''
        for n,t in p.params:
            type=TY[t]
            if p.i in generics and t=='N': type='^$T' if is_first else random.Random(f'{p.i} {n}').choice(['^T','^Node']); is_first=False
            ps+=f'{n}: {type}, '
        return f'f{p.i} :: proc({ps}k: int, a, b: Allocator{", e: $E" if p.i in generics else ""}){" -> "+TY[p.ret] if p.ret else ""} {{\n{lines}\n}}\n'
    if opt.mode=='structures':
        is_known=p.type!='V'; ps=''
        for n,t in p.params:
            type=re.sub(r'\bNode\b',f'Node({"" if is_known else "$"}V)',TY[t]); ps+=f'{n}: {type}, '; is_known|='$' in type
        if not is_known: ps='$V: typeid, '+ps  # nothing else says which one it is
        def typed(m): q=BYI(int(m[1])); return m[0]+(p.type+', ' if not any('Node' in TY[t] for _,t in q.params) else '')
        lines=re.sub(r'\bf(\d+)\(',typed,re.sub(r'\bNode\b',f'Node({p.type})','\n'.join(p.lines)))
        return f'f{p.i} :: proc({ps}k: int, a, b: Allocator){" -> "+re.sub(r"Node",f"Node({p.type})",TY[p.ret]) if p.ret else ""} {{\n{lines}\n}}\n'
    ps=''.join(f'{n}: {TY[t]}, ' for n,t in p.params); als=''.join(f', {x}: Allocator' if p.style[x]=='param' else f', {x} := {CTX[x]}' for x in 'ab' if p.style[x]!='context')
    return f'f{p.i} :: proc({ps}k: int{als}){" -> "+(TY[p.ret] if p.ret else p.fails) if p.ret or p.fails else ""} {{\n'+render('\n'.join(p.lines),run)+'\n}\n'
def render(s,run):
    if mode=='copies':
        s=re.sub(r'<%(\w+): (\w+)>',r'\1 := stack_new(\2); defer stack_free(\1)' if run else '',s)
        s=re.sub(r'<\*(\w+): (\w+\{[^<>]*\})>',r'stack_set(\1, \2)' if run else r'&\2',s)
        return s.replace('<guard>','defer free_all(a)' if run else 'runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()')
    if mode not in ('variables','fields','arrays','live','iterators','elements','returned','previous','lent'): return s
    s=re.sub(r'<@(\w+): (\S+?)>',r'\1_ := stack_new(\2); defer stack_free(\1_);' if run else '',s)
    s=re.sub(r'<!(\w+): (\S+?)>',r'\1_^ = {}' if run else r'\1: \2',s)
    s=re.sub(r'<&(\w+)>',r'\1_' if run else r'&\1',s)
    return re.sub(r'<(\w+)>',r'\1_^' if run else r'\1',s)
def implication(x):  # half of the disjunctions are written in the other way, programs stay the same
    m=re.match(r'(!?[\w.^]+|\S+ [!=]= (?:nil|""))( or )(?!.* ==> )',x)
    if not m or random.Random(f'{seed} {x}').random()<.5: return x
    c=m[1]; c=c.replace('==','!=') if '==' in c else c.replace('!=','==') if '!=' in c else c[1:] if c[0]=='!' else '!'+c
    return f'{c} ==> {x[m.end():]}'
def spell(p,x,is_loop=False):  # `live p from x` in the generators is `p via x`, names are sometimes qualified, programs stay the same
    S=random.Random(f'{seed} {p.i} {is_loop} {x}'); types=dict(p.params)
    def source(m):
        v,y=m[1],m[2]; root=re.match(r'\w+',y)[0]
        if '^' in y or types.get(root,'') in tuple('CTQ') and y!=root: return f'{v} via old({y})'
        if is_loop and re.match(r'\w+',v)[0]==root:  # the loop mostly changes it
            if root in types and S.random()<.8: return f'{v} via param({root}){y[len(root):]}'
            text=re.sub('[<>&]','','\n'.join(p.lines)); names=set(re.findall(r'(\w+) :=',text))|set(types)
            start=[n for r in re.findall(rf'^\t*{root} :?= (.*)',text,re.M)[:1] for n in re.findall(r'\b[a-z]\w*',r) if n in names and n!=root]
            w=S.random()
            if start and w<.75: return f'{v} via {S.choice(start)}'
            if w<.95: return f'live {v}'
        return f'{v} via {y}'
    # Slices and strings can be `nil` even without saying it.
    owned=[n+'^'*(t=='T') for n,t in types.items() if t in tuple('SXIWZT')]+['return']*(p.ret in tuple('SXIWZ'))
    owned+=re.findall(r'(\w+) := make\(\[\]',re.sub('[<>&]','','\n'.join(p.lines)))
    for n in owned:
        if S.random()<.6: x=re.sub(rf'(?<![\w.]){re.escape(n)} == nil or (?=\(?owns {re.escape(n)}(?![\w.^]))','',x)
    x=re.sub(r'live (\S+) from ([\w.^]+)',source,implication(x))
    if types and S.random()<.15: n=S.choice(list(types)); x=re.sub(rf'(?<![\w.(]){n}\b(?! (?:in|via) )',f'param({n})',x) if not x.startswith('each') else x
    if S.random()<.2: x=re.sub(r'\breturn\b','return(0)',x)
    return x
def proof(p):
    s=f'proc f{p.i}:\n'; S=random.Random(f'{seed} {p.i}'); kept=[]
    for k,al in getattr(p,'arena_list',[(k,al) for al,k in p.arena.items()]): s+=f'    {k} arena({al})\n'
    for r in getattr(p,'bor',[]):  # first, `requires live p^` needs `owns p`
        w=S.random() if r.startswith('live ') and ' from ' not in r else 1
        if w<.6: kept.append(f'{r[5:]} via old({r[5:]})')
        s+=f'    {"requires" if w<.3 else "borrows"} {spell(p,r)}\n'
    for r in p.req: s+=f'    requires {spell(p,r)}\n'
    for r in p.ens+kept: s+=f'    ensures {spell(p,r)}\n'
    for i,inv in enumerate(p.loops):
        if inv: s+=f'    loop {i+1}:\n'+''.join(f'        invariant {spell(p,x,True)}\n' for x in inv)
    return s
NUMBERS=''.join(f'predicate small_{t}(c: ^C_{t}):\n    owns c and c.m <= 9 and {"c.m >= 3" if t[0]=="u" else "-2 <= c.m"} and c.n < LIMIT\n' for t in ('int','u8','i8','i32','uint'))
def gen_numbers(i):  # `f(x, y, c, xs) -> r`, all numbers except `c.n` and lengths have type `p.type`
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.lines=[]; p.ret=None; p.kind='D'
    t=p.type=ch('int','int','u8','i8','i32','uint'); p.n=0; p.owned=ch('owns','owns','small','live'); is_signed=t[0]=='i'; vs=['r','x','y','x','y']; p.old=False
    def L(x,ind): p.lines.append(chr(9)*ind+x)
    def const(): return ch('0','1','2','3','7','100','LIMIT',*(['-1','-3','127'] if t!='u8' and is_signed else ['200']),*(['2147483647'] if t in ('int','i32') else []))
    def value(): return R.choice(vs) if R.random()<.7 else const() if R.random()<.7 else 'c.m' if t!='int' else ch('c.m','c.n','len(xs)')
    def op(): return ch('+','-','+','-','+','-','*','&','|')
    def expr(): return f'{R.choice(vs)} {op()} {value()}' if R.random()<.5 else f'{value()} {op()} {R.choice(vs)}' if R.random()<.5 else f'{R.choice(vs)} {ch("/","%")} {ch(2,3,7)}' if R.random()<.3 else value()
    def rel(): return ch('<','<=','>','>=','==','!=','<','<=','>','>=')
    def typed(e): return e if re.search(r'[a-z]',e) else f'{t}({e})'
    def atom(names,both=True):
        a=R.choice(names); b=R.choice(names) if both and R.random()<.6 else const()
        if t=='int' and R.random()<.2: b=ch('len(xs)','len(xs)','LIMIT')
        return f'{a} {rel()} {b}' if R.random()<.8 else f'{b} {rel()} {a}'
    def claim(names):
        w=R.random()
        return atom(names) if w<.7 else f'{atom(names)} ==> {atom(names)}' if w<.85 else f'{atom(names)} or {atom(names)}'
    memory=['c.m'] if p.owned=='owns' else []
    if p.owned=='owns': p.bor.append('owns c'); R.random()<.4 and p.bor.append(f'c.m {rel()} {const()}'); R.random()<.3 and p.bor.append('c.n <= 7')
    if p.owned=='small': p.bor.append(f'small_{t}(c)')
    for v in 'xy':
        if R.random()<.7: p.req.append(ch(f'{v} >= {ch(0,1,2)}',f'{v} > {const()}') if R.random()<.5 else f'{v} {ch("<","<=")} {ch(5,9,100,"y" if v=="x" else "x")}')
    if R.random()<.5: p.req.append(claim(['x','y']+memory*1))
    def block(ind,depth):
        for _ in range(ch(1,1,2,3)):
            w=R.random(); old=[q for q in procs if q.type==t]
            if w<.3: p.n+=1; v=f'v{p.n}'; L(f'{v} := {typed(expr())}; _ = {v}',ind); ind==1 and vs.append(v)
            elif w<.45: L(f'r = {typed(expr())}',ind)
            elif w<.55: L(f'r {ch("+=","-=","*=","+=","-=")} {value()}',ind)
            elif w<.65: L(f'{ch("c.m","c.m","c.m") if t!="int" else ch("c.m","c.n")} {ch("=","+=","-=")} {value()}',ind)
            elif w<.8 and depth<2:
                L(f'if {R.choice(vs)} {rel()} {value()} {{',ind); block(ind+1,depth+1); R.random()<.3 and L('return',ind+1); L('}',ind)
            elif w<.88 and depth<2 and ind==1:
                inv=[claim(['r','x','y']+memory)] if R.random()<.8 else []
                if p.owned!='live' and R.random()<.9: inv=p.bor+inv
                p.loops.append(inv)
                L(f'for i{len(p.loops)} in 0 ..< {ch(2,3)} {{' if R.random()<.5 else f'for r < {ch(3,9)} {{',ind); L(f'r += {ch(1,1,2)}' if 'for r' in p.lines[-1] else f'r {ch("+=","-=")} {ch("i%d"%len(p.loops) if t=="int" else 1,1)}',ind+1); R.random()<.4 and block(ind+1,2); L('}',ind)
            elif old: q=R.choice(old[-15:]); p.calls.add(q.i); L(f'r = f{q.i}({typed(value())}, {typed(value())}, c, {ch("xs","xs","xs[:]","xs[:len(xs) / 2]")})',ind)
    block(1,0); block(1,0); L('return',1)
    names=['r','r','r','x','y']+memory+(['old(c.m)'] if memory else [])
    for _ in range(ch(1,1,2)): p.ens.append(claim(names))
    return p
def src_numbers(p,run):
    head='(x, y: %s, c: ^C_%s, xs: []int) -> (r: %s)'%(p.type,p.type,p.type); body=' {\n'+'\n'.join(p.lines)+'\n}\n'
    if not run: return f'f{p.i} :: proc{head}{body}'
    e=[x for x in p.ens+p.bor]; check=lambda xs: ' && '.join(condition(x) for x in xs) or 'true'
    return f'f{p.i} :: proc{head} {{ expect({check(p.req+p.bor)}, {p.i}); old_m := c.m; _ = old_m; r = g{p.i}(x, y, c, xs); expect({check(e)}, {p.i}); return }}\ng{p.i} :: proc{head}{body}'
def condition(x):
    if x.startswith('owns'): return 'true'
    if x.startswith('small_'): t=x[6:-3]; return f'(c.m <= 9 && c.m >= {3 if t[0]=="u" else -2} && c.n < LIMIT)'
    x=x.replace('old(c.m)','old_m')
    if ' ==> ' in x: a,b=x.split(' ==> '); return f'(!({a}) || {b})'
    return '('+x.replace(' or ',' || ')+')'
def driver_numbers(p):
    t=p.type; values=f'{{0, 1, 2, 3, 5, 7, 8, 9, 99, 100, 101, max({t}), max({t}) - 1, min({t}), min({t}) + 1, {"max(%s) / 2"%t if t[0]=="u" else "-1, -2, -3"}}}'
    return f"""d{p.i} :: proc(k: int, a, b: Allocator) {{
	values := []{t}{values}; lengths := []int{{0, 1, 2, 5, 8, 100, 0}}; xs := make([]int, lengths[k]); counts := []int{{0, 4, 7, max(int), -1}}
	for x in values {{ for y in values {{ for m in values {{ for n in counts {{ c_ := C_{t}{{m, n}}; c := &c_
		if {' && '.join(condition(r) for r in p.req+p.bor) or 'true'} {{ f{p.i}(x, y, c, xs) }}
	}} }} }} }}
}}
"""
def gen_bounds(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.bor=[]; p.arena={}; p.loops=[]; p.lines=[]; p.ret=None; p.kind='E'; p.old=False
    p.tag=ch('','','#no_bounds_check ','#bounds_check '); p.n=0; arrays=['xs','xs','xs','ys']
    def L(x,ind): p.lines.append(chr(9)*ind+x)
    def tag(): return ch('','','','#no_bounds_check ','#no_bounds_check ','#no_bounds_check ','#bounds_check ')
    def index(): return ch('i','i','i','j','j','i + 1','j - 1','u','b','0','5','len(xs) - 1')
    def guard(a,e):  # sometimes it's wrong
        if e in ('u','b'): return f'{e} < {ch(6,6,6,6,7)}' # they can't be negative
        high=f'{e} < len({a})'
        if R.random()<.15: high=f'{e} <= len({a})'
        if R.random()<.1: high=f'{e} < len(ys)'
        return high if R.random()<.1 else f'{e} >= 0 && {high}'
    def leave(ind,in_loop): L(ch(*(['break','continue','break','continue','break outer' if p.outer else 'break'] if in_loop else []),'return','return 1, true','maybe(r) or_return','#no_bounds_check return','#bounds_check return'),ind)
    def access(ind,a,e,can_defer=True):
        w=R.random()
        if w<.45: L(f'{tag()}{a}[{e}] = {ch(1,2)}',ind)
        elif w<.6: L(f'{tag()}r += {a}[{e}]',ind)
        elif w<.8 and can_defer: L(f'{tag()}defer {a}[{e}] = {ch(1,2)}',ind)
        elif w<.9: p.n+=1; L(f'{tag()}q{p.n} := &{a}[{e}]; _ = q{p.n}',ind)
        else: p.n+=1; lo,hi=ch((e,''),('',e),('0',e),(e,'j'),(e,'len(xs)')); L(f'{tag()}v{p.n} := {a}[{lo}:{hi}]; for x in v{p.n} {{ r += x }}',ind)
    def block(ind,depth,in_loop):
        for _ in range(ch(1,2,2,3)):
            w=R.random(); a=R.choice(arrays); e=index(); a='ys' if e in ('u','b') else a
            if w<.35: access(ind,a,e)
            elif w<.6 and depth<3:
                L(f'{tag()}if {guard(a,e)} {{',ind); access(ind+1,a,e); R.random()<.4 and block(ind+1,depth+1,in_loop); R.random()<.4 and leave(ind+1,in_loop); L('}',ind)
            elif w<.66: L(f'assert({guard(a,e)})',ind); access(ind,a,e)
            elif w<.76 and depth<3: L(f'{tag()}{{',ind); block(ind+1,depth+1,in_loop); R.random()<.3 and leave(ind+1,in_loop); L('}',ind)
            elif w<.82 and depth<3: L(f'{tag()}when size_of(int) == 8 {{',ind); block(ind+1,depth+1,in_loop); L('}',ind)
            elif w<.9 and depth<2:
                k=f'k{p.n}'; p.n+=1; p.loops.append([]); is_outer=not p.labels and R.random()<.3; p.labels+=is_outer
                L(f'{"outer: " if is_outer else ""}{"" if is_outer else tag()}'+ch(f'for {k} in 0 ..< len({a}) {{',f'for {k} := 0; {k} < 2; {a}[{e}] = 1 {{'),ind)
                if ':=' in p.lines[-1]: L(f'{k} += 1',ind+1)
                else: L(f'{tag()}{a}[{k}] = 1',ind+1)
                was=p.outer; p.outer|=is_outer; block(ind+1,depth+1,True); R.random()<.3 and leave(ind+1,True); L('}',ind); p.outer=was
            elif depth<2:
                p.n+=1; L(f'{tag()}switch j {{',ind); L('case 0:',ind); block(ind+1,depth+1,in_loop); R.random()<.3 and L('break',ind+1); L('case 1:',ind); block(ind+1,depth+1,in_loop); L('}',ind)
    p.outer=False; p.labels=0
    for v in 'ij':
        if R.random()<.25: p.req.append(f'0 <= {v}')
        if R.random()<.25: p.req.append(f'{v} < {ch("len(xs)","len(xs)","6")}')
    block(1,0,False); L('return 0, true',1)
    return p
def driver_bounds(p):  # failed checks end the program, so each call has its own process
    return f"""d{p.i} :: proc(k: int, a, b: Allocator) {{
	if fail_at != -1 {{ return }}
	xs := make([]int, k / 2 * 2, a); ys := new([6]int, a); values := []int{{-600, -1, 0, 1, 2, 5, 6, 600}}
	for i in values {{ for j in values {{
		if !({' && '.join(p.req) or 'true'}) {{ continue }}
		pid := posix.fork()
		if pid == 0 {{ _, _ = f{p.i}(xs, ys, i, j, uint(max(i, j, 0)), u8(max(i, 0) % 256)); posix._exit(0) }}
		status: i32
		posix.waitpid(pid, &status, {{}})
		if int(status >> 8) & 255 != 0 {{ posix._exit(42) }}
	}} }}
}}
"""
def gen_library(i):
    p=P(); p.i=i; p.calls=set(); p.params=[]; p.req=[]; p.ens=[]; p.arena={}; p.loops=[]; p.lines=[]; p.ret=None; p.n=0; vs=[]; ss=[]; ps=[]; ds=[]
    def L(x,ind=1): p.lines.append(chr(9)*ind+x)
    def new(k): p.n+=1; return f'{k}{p.n}'
    makers=[q for q in procs if q.kind=='M']; cutters=[q for q in procs if q.kind=='C']; p.kind=ch('M','C','D','D','D','D')
    def text(): return ch('"lit"','"zz"',*ss,*ss,*ss,*[f'{v}[0]' for v in vs],*[f'slice.first({v})' for v in vs])
    def source():
        v=new('v')
        if makers and R.random()<.4: q=R.choice(makers); p.calls.add(q.i); L(f'{v} := f{q.i}(k, a, b)'); L(f'if len({v}) < 2 {{ return }}' if not p.ret else f'if len({v}) < 2 {{ return nil }}')
        else:
            L(f'{v} := make([]string, 3, a)'); L(f'if len({v}) != 3 {{ return{" nil" if p.ret else ""} }}'); own=R.random()<.6
            if own: t=new('s'); L(f'{t} := strings.clone("own", {ch("b","b","a")})'); ss.append(t); L(f'{v}[{ch(0,1)}] = {t}')
            if R.random()<.5: L(f'{v}[2] = {text()}')
        vs.append(v)
    def derive():
        v=R.choice(vs); al=ch('a','a','b'); c=R.random()
        if c<.35:
            w=new('v'); L(f'{w}, _ := '+ch(f'slice.clone({v}, {al})',f'slice.clone({v}, {al})',f'slice.concatenate([][]string{{{v}, {R.choice(vs)}}}, {al})',f'slice.repeat({v}, 2, {al})')); vs.append(w)
        elif c<.6:
            t=new('s'); o=new('o'); e=ch(f'{t} := slice.first({v})',f'{t} := slice.last({v})',f'{t}, {o} := slice.get({v}, k)',f'{t}, {o} := slice.min({v})',f'{t}, {o} := slice.max({v})',f'{t}, {o} := slice.split_first({v})',f'{t} := pick({text()}, ..{v})',f'{t} := {v}[0]'); L(e+(f'; _ = {o}' if o in e else '')); ss.append(t)
        elif c<.8:
            w=new('v'); o=new('o'); e=ch(f'{w}, {o} := slice.split_at({v}, 1)',f'{o}, {w} := slice.split_first({v})',f'{w}, {o} := slice.split_last({v})',f'{w} := {v}[1:]'); L(e+(f'; _ = {o}' if o in e else '')); vs.append(w)
        elif c<.92: q=new('q'); L(f'{q} := slice.{ch("first_ptr","last_ptr")}({v})'); ps.append(q)
        else: d=new('d'); L(f'{d}, _ := slice.clone_to_dynamic({v}, {al})'); ds.append(d)
    def change():
        v=R.choice(vs)
        if ds and R.random()<.4: d=R.choice(ds); L(f'add_all(&{d}, {ch(text(),text()+", "+text(),".."+v)})')
        elif ps and R.random()<.2: L(f'if {(q:=R.choice(ps))} != nil {{ {q}^ = {text()} }}')
        else: L(ch(f'slice.sort({v})',f'slice.reverse_sort({v})',f'slice.reverse({v})',f'slice.swap({v}, 0, 1)',f'slice.fill({v}, {text()})',f'slice.fill({v}, {text()})',f'slice.rotate_left({v}, k)',f'{v}[1] = {text()}'))
    def lose():
        c=R.random()
        if p.kind!='C' and p.arena and c<.25: L(f'free_all({R.choice(list(p.arena))})')
        elif c<.7: L(f'delete({R.choice(vs)}, {ch("a","a","b")})')
        elif ds and c<.8: L(f'delete({R.choice(ds)})')
        else: L(f'delete({R.choice(ss) if ss else R.choice(vs)+"[0]"}, {ch("b","b","a")})')
    def use():
        c=R.random(); v=R.choice(vs)
        if ps and c<.2: L(f'if {(q:=R.choice(ps))} != nil {{ read_all({q}^) }}')
        elif ds and c<.35: L(f'read_all(..{R.choice(ds)}[:])')
        elif ss and c<.7: t=R.choice(ss); L(ch(f'read_all({t})',f'read_all("l", {t}, {text()})',f'if slice.contains({v}, {t}) {{ touched += 1 }}'))
        else: L(ch(f'read_all(..{v})',f'read_all(..{v})',f'if slice.is_sorted({v}) {{ touched += 1 }}',f'if slice.equal({v}, {R.choice(vs)}) {{ touched += 1 }}',f'read_all({v}[0], {text()})'))
    if p.kind=='M':
        p.ret='X'; source(); [derive() for _ in range(ch(0,1,1,2))]; [change() for _ in range(ch(0,0,1))]; R.random()<.4 and lose(); L(f'return {vs[-1]}')
        al=ch('a','a','a','b'); p.ens.append(ch(f'owns return from {al}',f'owns return from {al} and each x in return: x in {ch("b","b","a")}',f'return in {al}'))
    elif p.kind=='C':
        p.ret=ch('S','X'); p.params=[('p0','X'),('p1','S')]; vs.append('p0'); ss.append('p1')
        for _ in range(R.randint(1,3)): ch(derive,derive,use,change)()
        L(f'return {R.choice(ss) if p.ret=="S" else R.choice(vs)}'); p.ens.append(ch('live return from p0','live return from p0','live return','live return from p1'))
    else:
        if R.random()<.5: p.arena={ch('a','b'):'borrows'}
        source()
        for _ in range(R.randint(2,7)):
            if cutters and R.random()<.25: q=R.choice(cutters); p.calls.add(q.i); t=new('s' if q.ret=='S' else 'v'); L(f'{t} := f{q.i}({R.choice(vs)}, {text()}, k, a, b)'); (ss if q.ret=='S' else vs).append(t)
            else: ch(derive,derive,change,lose,use)()
        R.random()<.6 and lose(); use(); use()
    for x in vs+ss+ps+ds:
        if x not in ('p0','p1') and not re.search(rf'\b{x}\b(?!,? :?=)',re.sub(rf'^.*:=','', '\n'.join(p.lines),flags=re.M)): p.lines.insert(len(p.lines)-bool(p.ret),f'\t_ = {x}')
    return p
nxt=0; total=0; msgs={}
for rnd in range(ROUNDS):
    old=list(procs); new=[] # in the modes `nested` and `lent` bodies of `old` aren't verified again, it would be slow
    for _ in range(NP):
        is_exit=opt.mode=='exits' and R.random()<.3
        is_word=opt.mode=='structures' and R.random()<.4
        is_context=opt.mode=='context' and R.random()<.5
        p=gen_exits(nxt) if is_exit else gen_words(nxt) if is_word else gen_context(nxt) if is_context else {'general':gen,'focused':gen_focused,'tiny':gen_tiny,'borrowed':gen_tiny,'walking':gen_tiny,'variables':gen_variables,'fields':gen_variables,'slices':gen_slices,'arrays':gen_arrays,'live':gen_live,'iterators':gen_iterators,'copies':gen_copies,'booleans':gen_booleans,'elements':gen_elements,'dynamic':gen_dynamic,'builders':gen_builders,'returned':gen_returned,'previous':gen_previous,'owned':gen_owned,'nested':gen_nested,'lent':gen_lent,'aliases':gen_aliases,'library':gen_library,'numbers':gen_numbers,'bounds':gen_bounds}[mode](nxt); nxt+=1; fix(p); opt.mode=='literals' and literalize(p); opt.mode=='indirect' and indirect(p); opt.mode=='context' and not is_context and use_context(p); opt.mode=='exits' and not is_exit and add_exits(p); opt.mode=='generics' and (p.params or p.ret) and R.random()<.7 and make_generic(p); opt.mode=='structures' and (use_items(p) if not is_word else setattr(p,'type','V' if p.ret else 'Word')); new.append(p)
    procs[:]=old+new; total+=len(new)
    text=HEAD; line=text.count('\n')+1; where=[]
    for p in procs:
        t=src(p); where.append((line,line+t.count('\n'),p.i)); text+=t; line+=t.count('\n')
    open(W+'/v/a.odin','w').write(text)
    open(W+'/v/a.proof','w').write(''.join(preds)+(ITERATORS if mode=='iterators' else LIBRARY if mode=='library' else NUMBERS if mode=='numbers' else RETURNED if mode=='returned' else PREVIOUS if mode=='previous' else NESTED_PREDS if mode=='nested' else LENT_PREDS if mode=='lent' else ALIASES if mode=='aliases' else 'proc maybe:\n' if mode=='bounds' else '')+('proc use_N:\nproc own_N:\n    borrows owns n\nproc swap_B:\n    borrows owns p\n' if mode=='copies' else '')+'trusted proc make_names:\n    ensures return in a\ntrusted proc make_one:\n    ensures return in a\n'+('proc make_node:\n    ensures return in a\n'+''.join(f'proc use_{k}:\n' for k in USED) if mode=='arrays' else '')+('proc exit_value:\n' if opt.mode=='exits' else '')+(''.join(f'proc swap_{k}:\n    borrows owns p\nproc cut_{k}:\n    borrows owns p and p^ in a\n    ensures return in a\n' for k in 'IXWZS') if opt.mode=='indirect' else '')+''.join(proof(p) if mode not in ('nested','lent') or p in new else 'trusted '+proof(p).split('    loop ')[0] for p in procs))
    try: 
        pr=subprocess.Popen([prover,W+'/v'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True); out,err=pr.communicate(timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        os.killpg(pr.pid,9); pr.communicate(); procs[:]=old; continue
    if not re.search(r'^\d+ errors',out,re.M): print(seed,'PROVER FAILED',err[:1500],out[:300]); sys.exit(1)
    bad=set()
    for m in re.finditer(r'a\.(odin|proof)\((\d+):\d+\) (Error|Unproved): (.*)',out):
        if 'is trusted' in m[4]: continue
        if m[1]=='proof':
            if mode not in ('previous','numbers') or "can't be read here" not in m[4] and 'contradict' not in m[4]: print(seed,'PROOF ERROR',m[0]); sys.exit(1)
            i=int(re.findall(r'^proc f(\d+):',''.join(open(W+'/v/a.proof').readlines()[:int(m[2])]),re.M)[-1]); bad|={i}|{q.i for q in procs if i in q.calls}; continue
        for x,y,i in where:
            if x<=int(m[2])<y: bad.add(i); kk=re.sub('`[^`]*`','_',m[4])[:70]; msgs[kk]=msgs.get(kk,0)+1
    while opt.mode in ('generics','structures') and (more:={p.i for p in procs if p.calls&bad}-bad): bad|=more # generic ones are verified when they get their first caller
    procs[:]=[p for p in procs if p.i not in bad]
BY={p.i:p for p in procs}
dr=[p.i for p in procs if not p.params and p.ret is None or mode in ('numbers','bounds')]
used=set(); st=list(dr)
while st:
    i=st.pop()
    if i not in used: used.add(i); st+=BY[i].calls
if opt.stats:
    for k,v in sorted(msgs.items(),key=lambda x:-x[1])[:12]: print(v,k)
RT=open(os.path.dirname(os.path.abspath(__file__))+'/runtime.odin.template').read()
open(W+'/r/rt.odin','w').write(RT.replace('DRIVERS',', '.join(f'{{{i}, d{i}}}' if BY[i].fails or opt.mode in ('context','numbers','bounds') else f'{{{i}, f{i}}}' for i in dr)))
open(W+'/r/a.odin','w').write(HEAD+''.join(src(BY[i],True) for i in sorted(used))+''.join(f'd{i} :: proc(k: int, a, b: Allocator) {{ _ = f{i}(k, a, b) }}\n' for i in dr if BY[i].fails)+''.join(driver(BY[i]) for i in dr if opt.mode=='context')+''.join(driver_numbers(BY[i]) for i in dr if mode=='numbers')+''.join(driver_bounds(BY[i]) for i in dr if mode=='bounds'))
c=subprocess.run(['odin','build',W+'/r','-out:'+W+'/x','-o:none',*opt.build_flags.split()],capture_output=True,text=True)
if c.returncode: print(seed,'BUILD FAILED',c.stderr[:800]); sys.exit(1)
r=subprocess.run([W+'/x'],capture_output=True,text=True,timeout=600)
print(seed,f'accepted {len(procs)}/{total} drivers {len(dr)} used {len(used)} loops {sum(len(BY[i].loops) for i in used)} params {sum(len(BY[i].params) for i in used)}',r.stdout.strip().replace('\n',' | ')[:400],flush=True)
if 'BUG' in r.stdout or r.returncode: print('kept in',W); sys.exit(1)
shutil.rmtree(W)
