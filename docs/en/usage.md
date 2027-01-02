# Usage

odin-prove verifies that every access of an Odin program goes to live memory and that nothing is freed twice or with a
wrong allocator. Memory which is never freed is not an error. `nil`, threads and results of procedures are not
checked. Bounds of slices are checked by the program when it runs, so `-no-bounds-check` can't be used. Where
`#no_bounds_check` turns the check off, [bounds must be proved](proofs.md#unchecked-bounds). The verifier relies on `assert`, which also
checks that `pop` and `pop_front` don't get an empty dynamic array. So a program which calls any of them can't be compiled with
`-disable-assert`.

The result holds only for runs which don't access memory through `nil`. The verifier assumes that the program ends there,
but the compiler can omit such an access or continue with a garbage value instead. An access which always goes through
`nil` is an error. With `-check-nil` every access where `nil` can't be ruled out is an error too, and the result then
holds for all runs. In that case the pointer or the error returned by `new` must be checked before the pointer is used.

Allocators are assumed to make `new` and `make` return either memory or an error. It isn't true for the empty allocator
`Allocator{}`, which returns `nil` without an error. It isn't assumed for types of size zero.

The result also relies on the compiler, on Z3 and on contracts of procedures which aren't proved. When procedures of the
package are called from another package, nobody checks their `requires` there. Neither does anybody check what other
packages store to global variables of the package.

Procedures which need something that can't be verified yet (see [below](#what-isnt-verified-yet)) are reported as
unproved.

## Running

```
./build.sh          # builds build/odin-prove
./build.sh test     # runs the tests
build/odin-prove <package directory> [-check-nil] [-contracts:<directory>] [-trace:<procedure>] [-trace-z3:<file>] [odin check flags]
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

## First proof

Contracts and invariants are in files with the extension `.proof` in the directory of the package, see
[proofs](proofs.md). Behavior of the language which can be surprising is described in [Odin edge cases](odin.md).
`list.odin` contains

```
package list

import "base:runtime"

Allocator :: runtime.Allocator

Node :: struct {
	next: ^Node,
}

list_destroy :: proc(first: ^Node, a: Allocator) {
	n := first
	for n != nil {
		free(n, a)
		n = n.next
	}
}
```

and `list.proof` next to it says that the procedure takes over the whole list and that `n` is the rest of it:

```
predicate list(n: ^Node, a: Allocator):
    n == nil or (owns n from a and list(n.next, a))

proc list_destroy:
    requires list(first, a)
    loop 1:
        invariant list(n, a)
```

`odin-prove` finds that the freed node is read:

```
list.odin(15:7) Error: `n.next` isn't proved to be in live memory
	lost at 14:3: `free(n, a)`
	owned here: `list(n.next, a)` (from 13:2)
1 errors, 0 unproved
0 of 1 procedures proved
not proved: list_destroy
```

When `n.next` is stored to a variable before `free`, the procedure is proved:

```
0 errors, 0 unproved
1 of 1 procedures proved
```

## Output

There are two kinds of messages:

- `Error`: the code or its proof is wrong, or it contains something which isn't supported yet.
- `Unproved`: the result relies on something which nobody verified. It's reported for each `trusted proc` of the package,
  for the first call of each library procedure and for procedures which the verifier can't handle yet.

When ownership is missing, the message says where it was lost and what is owned at that place. `?` is a value for which
the program has no name.

The summary at the end says how many procedures of the package are proved. `trusted proc` isn't counted. It's followed
by lists of procedures which the result relies on:

- `not proved`: procedures with an error, with something unsupported, or all of them when some contract or
  predicate has a wrong name or type.
- `trusted`: each `trusted proc` of the package and called library procedures.

At the end, `generic and never called, so not verified` lists [generic procedures](proofs.md#generic-procedures) which nobody
calls in the package. Nothing is known about their bodies and contracts. Other generic procedures are counted once and they are
proved only when they are proved for all uses.

Exit codes are 0 (everything is proved), 1 (errors), 2 (no errors, but the result relies on something unproved) and
3 (the check could not run).

## Tracing

`-trace:<procedure>` prints how the procedure is verified, before the usual output. The name is the same as in `.proof`
files, for example `outer.inner`, and `-trace:` without a name prints all procedures. This is a part of the trace of
`list_destroy` with the error from [the first proof](#first-proof):

```
14:3 free(n, a)
	owned: list(n, a)
	facts: n != nil
	prove n == nil: no
	prove n != nil: yes
	unfold list(n, a)
		prove n == nil: no
		prove n != nil: yes
		+ owns n from a
		+ list(n.next, a)
	- owns n from a: `free(n, a)`
15:3 n = n.next
	owned: list(n.next, a)
	facts: n != nil
```

Each statement is preceded by what is known there:

- `owned`: what the procedure owns. In loops `owned outside of the loop` can't be used, because no invariant mentions
  it.
- `shared`: memory which is `in` some allocator or `live`.
- `borrowed`: pointers to memory which is reachable from something else.
- `values`: variables and fields of owned memory with the same value as something else.
- `changed`: allocators from `context` which were changed. Elsewhere in the trace and in messages `context.allocator` means
  the original one.
- `facts`: conditions which hold on this path.

Then it says what the statement does: `+` is obtained, `-` is lost (with the reason), `unfold` replaces a predicate by
its body, `join` returns a field to its structure, or an element or a part to its array, after it was owned separately, `elements` is an array about whose
elements something starts to hold, `check` is a contract or an invariant which must hold, `assume` is one which is relied
on, and `prove` is a question with its answer. `no` isn't an error by itself, the verifier only tries something else.

The body is verified path by path. `split` means that both answers are possible: the path continues with the written one
and a later path with the opposite. What the paths have in common is printed only once.

`t12` is a value for which the program has no name now, for example the previous value of a variable. `f()` is a result
of the last call. `static`, `live`, `stack` and `forever` in `facts` stand for allocators of static data, of live memory,
of local variables and of global ones.

At first the verifier supposes that loops don't change pointers in [variables whose address is
used](proofs.md#addresses-of-variables). When it finds out that a loop does, it says so in the trace and verifies the
procedure again from the beginning.

`-trace-z3:<file>` writes queries for Z3 to the file, for all procedures or only for the one from `-trace`. Comments say
which line and condition they belong to. The file can be run again by `z3 -smt2 <file>`, `unsat` means `yes` and `sat`
means `no`. Values are called `t12` there too. Obvious answers aren't in the file, because Z3 isn't asked. The file
contains also queries from the search for [contradictory assumptions](proofs.md#contradictory-assumptions), for which
the trace prints only the result.

Tracing changes neither the result nor the queries.

## Larger examples

[`examples/text_match`](../../examples/text_match) contains an unchanged copy of `core:text/match` with its proofs. 38 of its
41 procedures are proved and the other 3 are `trusted`:

- `gsub_with` calls a pointer to a procedure,
- `matcher_match` and `matcher_capture` have `#no_bounds_check` and can really return a string which is out of bounds of the text.

The last two show why `trusted` contracts need care. It seems that `matcher_capture` returns a part of the text, which
would be `ensures return via matcher`. That doesn't hold: the pattern `hello()` captures the position after `hello`, and
when the text ends there, `matcher_capture` returns the byte after its end. Its contract therefore promises nothing about the
result and the verifier doesn't allow reading it.

[`examples/slashpath`](../../examples/slashpath) is an unchanged copy of `core:path/slashpath`. All its 17 procedures are proved
and only contracts of called library procedures are trusted. Some contracts say less than the procedures do:

- `clean`, `dir` and `join` can return just the beginning of an allocated block, which can't be freed separately, so the result is
  only `in allocator`.
- `join` needs `arena(context.temp_allocator)`, see [guards](proofs.md#guards-of-the-temporary-allocator).

[`examples/intrusive_list`](../../examples/intrusive_list) is an unchanged copy of `core:container/intrusive/list`, a doubly linked
list whose nodes are fields of other structures. 15 of its 22 procedures are proved:

- `iterator_*` and `iterate_*` are generic and nobody calls them in the package,
- `remove_by_proc` and `remove_by_proc_contextless` are `trusted`, because they call a pointer to a procedure. It mustn't free the node, because the list reads
  it after the call.

The contracts are long, 153 lines for 280 lines of code. They list the nodes which each procedure uses and with
[`old`](proofs.md#values-from-before-the-call) also what has changed and what has stayed the same. Thanks to that callers can use
the list with nodes in local variables too.

[`examples/small_array`](../../examples/small_array) is an unchanged copy of `core:container/small_array`. All procedures are generic,
so `use.odin`, which calls them, was added. 19 of its 23 procedures are proved, including all 5 with `#no_bounds_check`:

- `resize` is `trusted`, because it calls `intrinsics.mem_zero`,
- `push_front`, `pop_front` and `pop_front_safe` are `trusted`, because they write through the result of `slice`. According to its
  contract it could lead to the length of the array too.

Procedures with `#no_bounds_check` rely on `a.len <= N`, so the contracts require it and promise it back. `consume` therefore
needs also `count >= 0`, for a negative number it would make the length larger than the array.

## Supported code

- Statements: declarations of variables, assignments, `if`, `switch` (except for `switch x in y`), `for` with a condition
  or through numbers, slices and arrays: `for i in 0 ..< n`, `for x, i in xs`, `for &x in xs` (also with
  `#unroll`), or through [results of calls](proofs.md#iterators) `for x in next(&it)`, `break`, `continue`, `fallthrough`,
  `return`, `defer`, blocks, `when`, `#assert` and calls. Only the branch of `when` chosen by the compiler is verified. Constants, types and nested procedures can be declared too.
- Expressions: variables, constants, values of enumerations, literals, fields, `p^`, `&x`, `&p.field`, `xs[i]`,
  `&xs[i]`, `xs[i:j]`, `len(xs)`, arithmetic, comparisons and calls. `xs` can also be a pointer to an array, a slice or a string.
  A slice literal can be only an argument of a call, `f({1, 2})` or `f([]int{1, 2})`.
- [Variadic parameters](proofs.md#variadic-parameters) `xs: ..int`, except for `#c_vararg`.
- Literals of structures and fixed arrays: `Node{value = 1}`, `Node{first, 1}`, `[2]int{1, 2}`. The type can be left out
  where the compiler knows it: `n^ = {value = 1}`, `return {}`, `f({value = 1})`. Fields which aren't mentioned are zero.
  The whole literal is evaluated before it's stored, so `t = {x = t.y, y = t.x}` swaps the fields. `{}` is a zero value of
  all supported types.
- Conversions between numbers, booleans and enumerations: `int(x)`, `cast(int)x`, `transmute(u32)x` and `auto_cast x`. The
  value is known to stay the same only when the new type contains all values of the original one. `int` has 32 or 64 bits
  depending on the target, so it isn't true for `int(x)` where `x` is `i64`.
- Conversions of bytes to a string: `string(bytes)`, `cast(string)bytes` and `transmute(string)bytes`.
- Literals of dynamic arrays `[dynamic]int{1, 2}`, which need `#+feature dynamic-literals` in Odin.
- Addresses of literals `&Node{value = 1}` of structures and fixed arrays, except for headers of loops and `case`.
- Comparisons of allocators `a == b`. When they differ, it still isn't known whether they use different arenas.
- Conditional expressions `x if c else y` and `c ? x : y`. They split the path in the same way as `if`. Elements of their
  fixed arrays can't be read, such as `(a if c else b)[0]` and `for x in a if c else b`. The compiler doesn't copy the array,
  so later changes of `a` or `b` would be visible. The result must be stored to a variable first.
- `or_return`, `or_break` and `or_continue` when the last value is a boolean, an enumeration or a pointer. They split the
  path in the same way as `if`. `or_break` and `or_continue` can't be in a header of a loop or in `case`, because it isn't
  obvious which loop they belong to: in the initialization and the condition of `for` it's this loop, in its post statement,
  in the range of `for x in` and in `case` it's the outer one. The value can be stored to a variable before, or the
  expression can be moved to the body of the loop.
- `min` and `max` of numbers and enumerations, also `max(u8)`.
- Global variables of the checked package whose values contain neither `cast`, `auto_cast` nor calls, except for
  conversions such as `u8(5)`, `len`, `min` and `max`. After `cast` a pointer could refer to memory of another type.
- `context.allocator` and `context.temp_allocator`, see [proofs](proofs.md#allocators-from-context). They can be changed only
  by a separate statement in a block, such as `context.allocator = a`. Due to bugs in the compiler it can't be done
  - in `defer`: code after a conditional `return` could then use a wrong allocator
    ([#8218](https://github.com/odin-lang/Odin/issues/8218)),
  - for the second time in the same block when there is a `defer` between the changes: the deferred statement could use the new
    allocator instead of the old one ([#9021](https://github.com/odin-lang/Odin/issues/9021)).
- Default values of parameters and results: numbers, booleans, enumerations, strings, `nil`, `{}`, `#caller_location`,
  `#caller_expression`, constants and both allocators from `context`. An argument with another default value, for example a
  global variable with a pointer, must be passed explicitly. In library procedures only values written directly in the
  declaration are known, not constants.
- [Generic procedures](proofs.md#generic-procedures) of the checked package and of libraries, including `$S/[]$E`, `$N: int`,
  `$T: typeid`, `where` and groups of procedures.
- [Generic structures](proofs.md#generic-structures) with concrete types, such as `List(int)`, also from other packages, and in
  generic procedures with their parameters, such as `^List($T)` and `^$L/List($T)`. The same applies to them as to other types
  with the same name in several packages, see below: names are compared with arguments, like `Node(int)`.
- A called procedure must have a contract, even an empty one. Built in are `new`, `free`, `free_all`, `make` and `delete`
  for slices, strings and dynamic arrays, `copy`, `assert`, `ensure`, `assert_contextless`, `ensure_contextless`,
  `runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD`, which must be a separate
  statement in a block, and [procedures for dynamic arrays](proofs.md#dynamic-arrays): `append`, `append_nothing`, `inject_at`,
  `assign_at`, `pop`, `pop_safe`, `pop_front`, `pop_front_safe`, `ordered_remove`, `unordered_remove`, `remove_range`, `clear`,
  `reserve`, `resize` and `shrink`. Variants `non_zero_*` too, but `non_zero_make` and `non_zero_resize` only for elements
  without pointers and booleans. Some procedures from `core:slice`, `core:strings`, `core:unicode` and `core:unicode/utf8` have a
  contract in the directory [`contracts`](../../contracts), others can be [added](proofs.md#library-procedures). Contracts of packages
  which aren't a part of Odin can't be written yet.
- Types from other packages, even if the program never names them: after `m := match.matcher_init(s, "%a+")` fields of `m`
  can be read and used in contracts. The verifier looks for their declarations in the source code, in files for all targets.
  When it finds several of them, for example in branches of `when`, it knows nothing about the type.
- `odin check` writes types without names of packages. When two different types have the same name and the program uses
  values of both, using their fields is refused. It doesn't matter when the other type is only inside of a structure from
  another package and the program doesn't access it.
  Your own type named `Allocator` or `Allocator_Error` therefore can't be used, even if the program never names the one
  from `runtime`.

## What isn't verified yet

- Parameters of other types than pointers, strings, slices, dynamic arrays, numbers, booleans, enumerations, allocators, fixed
  arrays and structures. Memory which contains other types, such as maps or `any`, can't be passed as a
  [live parameter](proofs.md#live-parameters) and they can't be stored to memory which is `in a`.
- Fields whose type the verifier can't find out, for example `[size_of(T)]u8`: they aren't known to be zero after `new`,
  a declaration without a value or in a literal which doesn't mention them.
- Growing a dynamic array in a global variable.
- `#unroll(n, tail=...)` where [`#no_bounds_check`](odin.md#no_bounds_check) applies.
- Maps, `[dynamic; N]T`, enumerated arrays `[Enum]T`, loops through strings and `#reverse for`.
- Generic procedures from packages which aren't a part of Odin, a generic procedure as a value, and `size_of` elsewhere than in
  the condition of `when`.
- Other conversions of pointers, strings and slices, `transmute` to a boolean, `x when c else y` and `or_else`.
- Slice literals outside of calls and literals with fields found through `using`.
- Fields of constants whose type is a structure: the constant can be used, but nothing is known about its pointers and
  strings.
- Fields of arrays such as `v.x` or `v.xy`, comparisons of arrays which contain pointers or strings.
- Addresses of variables and fields and elements of slices and arrays whose size may be zero.
- Global variables which point to memory from an allocator, global variables from other packages, from `foreign` blocks and
  those with other attributes than `private` and `rodata`. Assertions can't mention global variables.
- A field after `old(...)` and allocators in it, see [proofs](proofs.md#values-from-before-the-call).
- Freeing a node found by another procedure, removing it from its list or storing pointers to it, when the list is owned.
- Invariants which own a list and have a pointer to it at the same time, such as `list(first, a) and n via first`.
  A loop therefore can't go through a list and store pointers to it or remove its nodes.
- Calls of procedures with attributes `deferred_*`, except for `runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD`.
- Calls of procedures with `@(disabled=...)` when the value is `true`: [the compiler removes them](odin.md#disabled), so the
  contract wouldn't hold. They are also refused when the verifier doesn't know the value. It understands only constants and `!`, `&&` and `||`, so instead of
  `@(disabled=ODIN_OS != .Linux)` declare `IS_OTHER :: ODIN_OS != .Linux` and write `@(disabled=IS_OTHER)`. The body of the
  procedure is always verified, except for disabled generic ones.
- Calls `f(g())` where `g` returns several values and each of them is one argument. The values must be stored to variables
  first.
- Borrowing from a slice literal, such as `find_name({"a", "b"})` with `ensures live return`.
- Passing an owned slice or array as a live parameter or making it `in a`, when nothing is known about its
  [elements](proofs.md#pointers-in-elements) and they can contain pointers.
- Allocators whose state is in memory of a [`#no_alias`](proofs.md#parameters-with-no_alias) parameter, such as
  `f(&arena, virtual.arena_allocator(&arena))`. The verifier doesn't know about the state.
- Allocators which aren't parameters of the procedure or from its `context`, when their `arena` isn't owned either.
- Other fields of `context` and assigning the whole `context`.
- Contracts which can hold only after more than 16 predicates are unfolded, see
  [contradictory assumptions](proofs.md#contradictory-assumptions).
- Procedures with more than 10,000 paths. Each `if` which can't be decided may double their number, a `switch`
  may multiply it by the number of its cases. When a procedure has an error, only the first 50 paths are searched for
  other errors.
