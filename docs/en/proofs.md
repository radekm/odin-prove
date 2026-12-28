# Proofs

All `.proof` files in a directory belong to the package there.

```
predicate list(n: ^Node, a: Allocator):
    n == nil or (owns n from a and list(n.next, a))

proc list_destroy:
    requires list(first, a)
    loop 1:
        invariant list(n, a)
```

## Assertions

- `owns p from a`: `p` isn't `nil`, was allocated from `a` and nobody else owns it. It can be freed with `free(p, a)`.
- `p in a`: `p` can be used until `a` is reset. It's `nil`, an empty string, immutable static data such as a string
  literal, or it points to memory allocated from `a` since its last reset. It never allows `free`. Pointers read from such
  memory are `in a` too, and only pointers which are `in a` can be stored there.
- `arena(a)`: nobody else uses `a`, so `free_all(a)` is allowed, see [below](#arenas).
- `A and B`: both hold and no memory is owned by both, see [below](#and).
- `A or B`: `B` holds when `A` doesn't. `A` can be only a comparison, see [below](#or).
- `==`, `!=`: a pointer or a slice with `nil`, two pointers of the same type, or a string with `""`.
- `name(...)`: a predicate declared in the same package. When it uses itself or a predicate declared later, `owns` must
  precede that use. Allocators in a predicate must be its parameters.

An assertion can read only memory which it owns thanks to a preceding `owns`. So `owns n from a and list(n.next, a)` is
fine, but `list(n.next, a) and owns n from a` can't read `n.next`.

### `and`

Memory has only one owner, so `owns p from a and owns q from a` also means that `p` and `q` are different blocks. Without
it, `free(p, a)` followed by `free(q, a)` could free the same block twice. For the same reason
`owns n from a and list(n.next, a)` means that `n` isn't in the rest of the list.

This applies only to `owns`, `arena` and predicates which contain them. `in` and comparisons own nothing:

- `p in a and q in a`: `p` and `q` can be equal.
- `owns p from a and p != nil`: both parts are about `p`, only the first one owns it.
- `owns p from a and owns p from a`: never holds.
- `arena(a) and arena(b)`: `a` and `b` are different arenas.

Several `requires` of a procedure mean the same as one with `and`. So do several `ensures` and several invariants of
a loop.

### `or`

When `A` holds, `A or B` says nothing about `B`. So `n == nil or owns n from a` means that either `n` is `nil` and nothing
is owned, or `n` isn't `nil` and it's owned.

The verifier continues separately for each possibility, so it must be able to tell them apart. A comparison can be
decided, ownership can't: nothing in a running program says which part of `owns p from a or owns q from a` holds, so
neither pointer could be freed. That's why `owns`, `in`, `arena`, predicates and `and` can't be on the left side.

There can be more possibilities, all but the last one must be comparisons: `p == nil or p == q or owns p from a`.

## Arenas

```
insert :: proc(root: ^Tree, a: Allocator) -> ^Tree {
	added := new(Tree, a)
	if root != nil {
		root.child = added
		added.parent = root
	}
	return added
}
```

```
proc insert:
    requires root in a
    ensures return in a
```

A procedure can allocate from each allocator which it has as a parameter and the caller guarantees that the arena isn't
reset during the call. Pointers which were `in a` before calling `insert` therefore stay `in a`. When the contract
contains `requires arena(a)` or `borrows arena(a)`, the procedure can also reset the arena, so after the call nothing
from it can be used, except for what `ensures` returns.

After `free_all(a)` everything from `a` is lost: pointers `in a`, `owns p from a` and predicates with the parameter `a`.
Memory from another allocator `b` stays live only when `b` is known to be a different arena. Different values of
`Allocator` can use the same arena, so it's known only when `b` can be used independently: it's another parameter, or
`arena(b)` is owned too. An allocator read from a structure isn't enough.

`owns p from a` becomes `p in a` when it's needed, for example when `p` is stored to memory which is `in a`. It can't be
reversed and `p` can't be freed separately anymore. Everything `p` points to must be `in a` too, so blocks owned by its
fields are converted with it.

The verifier doesn't remember contents of memory which is `in a`, because other pointers can change it. Two reads of
`n.child` can give different values, so a check for `nil` must use a local variable when `-check-nil` is on or when
a contract needs the result. An allocator can be stored to such memory, but it can't be used after it's read back.

## Procedures

- `requires` must hold when the procedure is called, `ensures` when it returns and `borrows` in both cases.
- `return` is the only result, named results have their names. Results can be used in `ensures` and invariants.
- A parameter with a pointer which isn't mentioned by `owns`, `in` or a predicate must be live during the whole call,
  including everything reachable from it.
- Nested procedures are written as `outer.inner`.
- The body of a `trusted proc` isn't verified and the procedure is reported as unproved.
- `main` and procedures with `@(init)`, `@(fini)` or `@(test)` can't have `requires` or `borrows`.

## Loops

A loop is identified by its label or by its order in the procedure, starting from 1. Nested procedures are counted
separately. An invariant holds before each evaluation of the condition. It can use local variables visible there, but not
the variable of `for x in xs`.

The condition and the body of a loop can use only memory owned by the invariants. Everything else owned before the loop
is available again after it.

Pointers which are `in a` can be used in the loop without an invariant, unless the invariants own `arena(a)`. If they
do, an iteration can reset the arena, so nothing from it stays live except for what the invariants mention. If they
don't, the loop can only allocate from `a`.

## Grammar

Indentation and line breaks have no meaning and `//` starts a comment. Keywords are recognized by their position, so
variables can be called `from` or `arena`.

```
file      = { predicate | proc } .
predicate = "predicate" NAME "(" [ NAME ":" type { "," NAME ":" type } ] ")" ":" assertion .
proc      = [ "trusted" ] "proc" NAME { "." NAME } ":" { contract } { loop } .
contract  = ( "requires" | "ensures" | "borrows" ) assertion .
loop      = "loop" ( NUMBER | LABEL ) ":" "invariant" assertion { "invariant" assertion } .

assertion = conjunct { "or" conjunct } .
conjunct  = atom { "and" atom } .
atom      = "owns" path "from" path
          | path "in" path
          | value ( "==" | "!=" ) value
          | NAME "(" [ value { "," value } ] ")"
          | "(" assertion ")" .
value     = path | '""' .
path      = ( NAME | "return" | "nil" ) { "." NAME | "^" } .
type      = { "^" } NAME [ "." NAME ] .
```
