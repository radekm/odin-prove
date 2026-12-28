# Usage

odin-prove verifies that every access of an Odin program goes to live memory and that nothing is freed twice or with a
wrong allocator. Memory which is never freed is not an error. Bounds, `nil`, threads and results of procedures are not
checked.

**The tool isn't finished:** contracts and code are read and checked for names, types and unsupported constructs. Bodies
of procedures are not verified yet, so the exit code is never 0.

```
./build.sh          # builds build/odin-prove
./build.sh test     # runs the tests
build/odin-prove <package directory> [odin check flags]
```

It runs `odin` from `PATH`, which must support `-export-semantics` (dev-2026-12). Only files which `odin check` uses for
the given flags are checked.

The tests also need the solver [Z3](https://github.com/Z3Prover/z3) in `PATH` (version 5.5.0 was tried). The tool itself
will start using it when it verifies bodies of procedures.

Contracts and invariants are in files with the extension `.proof` in the directory of the package, see
[proofs](proofs.md).

There are two kinds of messages:

- `Error`: the code or its proof is wrong, or it contains something which isn't supported yet.
- `Unproved`: the result relies on a contract which nobody verified. It's reported for each `trusted proc` of the package
  and for the first call of each library procedure.

Exit codes are 0 (everything is proved), 1 (errors), 2 (no errors, but the result relies on something unproved) and
3 (the check could not run).

## Supported code

- Statements: declarations of variables, assignments, `if`, `for` with a condition or `for x in slice`, `break`,
  `continue`, `return`, blocks and calls. Constants, types and nested procedures can be declared too.
- Expressions: variables, constants, literals, fields, `p^`, arithmetic, comparisons and calls. A slice literal can be
  only an argument of a call.
- Allocators must be passed explicitly: `new(T, a)`, not `new(T)`.
- A called procedure must have a contract, even an empty one. Library procedures with a contract are `new`, `free`,
  `free_all`, `strings.clone` and `strings.concatenate`. Contracts for other packages can't be written yet.
- Types are exported without names of packages. When two different types have the same name, using their fields is refused.
