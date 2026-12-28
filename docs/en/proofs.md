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
- `arena(a)`: nobody else uses `a`, so `free_all(a)` is allowed.
- `A and B`: both hold and the memory they own is different.
- `A or B`: `B` holds when `A` doesn't. `A` can be only a comparison.
- `==`, `!=`: a pointer or a slice with `nil`, two pointers of the same type, or a string with `""`.
- `name(...)`: a predicate declared in the same package. When it uses itself or a predicate declared later, `owns` must
  precede that use. Allocators in a predicate must be its parameters.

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
