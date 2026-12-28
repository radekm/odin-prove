# Usage

odin-prove verifies that every access of an Odin program goes to live memory and that nothing is freed twice or with a
wrong allocator. Memory which is never freed is not an error. Bounds, `nil`, threads and results of procedures are not
checked.

The result holds only for runs which don't access memory through `nil`. The verifier assumes that the program ends there,
but the compiler can omit such an access or continue with a garbage value instead. An access which always goes through
`nil` is an error. With `-check-nil` every access where `nil` can't be ruled out is an error too, and the result then
holds for all runs. In that case the pointer or the error returned by `new` must be checked before the pointer is used.

Allocators are assumed to make `new` return either a pointer or an error. It isn't true for the empty allocator
`Allocator{}`, which returns `nil` without an error. It isn't assumed for types of size zero.

**The tool isn't finished:** procedures which need something it can't verify yet (see [below](#what-isnt-verified-yet))
are reported as unproved.

```
./build.sh          # builds build/odin-prove
./build.sh test     # runs the tests
build/odin-prove <package directory> [-check-nil] [odin check flags]
```

It runs `odin` from `PATH`, which must be dev-2026-12a or later. Older versions pass larger structures by reference, so
a procedure could read its parameter after the original is freed. Only files which `odin check` uses for the given flags
are checked.

The solver [Z3](https://github.com/Z3Prover/z3) must be in `PATH` too (version 5.5.0 was tried).

The verifier itself is tested by random procedures, it needs Python and Linux. Procedures which it accepts are run and
no run can access dead memory. `BUG` in the output means that the verifier accepted wrong code.

```
fuzz/run.sh 1 10               # tests seeds from 1 to 10, other modes are described in `fuzz/fuzz.py`
fuzz/mutate.py                 # breaks rules of the verifier one by one and checks that something notices it
```

Contracts and invariants are in files with the extension `.proof` in the directory of the package, see
[proofs](proofs.md).

There are two kinds of messages:

- `Error`: the code or its proof is wrong, or it contains something which isn't supported yet.
- `Unproved`: the result relies on something which nobody verified. It's reported for each `trusted proc` of the package,
  for the first call of each library procedure and for procedures which the verifier can't handle yet.

When ownership is missing, the message says where it was lost and what is owned at that place. `?` is a value for which
the program has no name:

```
list.odin(25:7) Error: `n.next` isn't proved to be in live memory
	lost at 24:3: `free(n, a)`
	owned here: `list(n.next, a)` (from 23:2)
```

Exit codes are 0 (everything is proved), 1 (errors), 2 (no errors, but the result relies on something unproved) and
3 (the check could not run).

## Supported code

- Statements: declarations of variables, assignments, `if`, `for` with a condition or `for x in slice` (also
  with `#unroll`), `break`, `continue`, `return`, blocks and calls. Constants, types and nested procedures can be declared
  too.
- Expressions: variables, constants, literals, fields, `p^`, arithmetic, comparisons and calls. A slice literal can be
  only an argument of a call.
- Allocators must be passed explicitly: `new(T, a)`, not `new(T)`.
- A called procedure must have a contract, even an empty one. Library procedures with a contract are `new`, `free`,
  `free_all`, `strings.clone` and `strings.concatenate`. Contracts for other packages can't be written yet.
- Types are exported without names of packages. When two different types have the same name, using their fields is refused.

## What isn't verified yet

- Parameters of other types than pointers, strings, slices, numbers, booleans, enumerations, allocators and structures.
  Memory which contains other types, such as maps or `any`, can't be passed as a
  [live parameter](proofs.md#live-parameters) and they can't be stored to memory which is `in a`.
- Loops which walk through a live parameter, such as `for n != nil { n = n.next }`. An invariant can't say that `n` is
  still live, so accesses through it are reported as errors. Recursion works.
- Passing an owned slice whose elements contain pointers as a live parameter, or making it `in a`.
- Allocators which aren't parameters of the procedure and whose `arena` isn't owned.
- Procedures with more than 10,000 paths. Each `if` which can't be decided may double their number. When a procedure has
  an error, only the first 50 paths are searched for other errors.
