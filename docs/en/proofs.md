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

- `owns p from a`: `p` was allocated from `a` and nobody else owns it. For a pointer it means "I have the memory": `p` isn't `nil`
  and it can be freed with `free(p, a)`. For [slices, strings](#slices-and-strings) and [dynamic arrays](#dynamic-arrays) it means
  "I have the whole block, if there is any": `p` can be `nil` and it can be freed with `delete`. When it can't be `nil`, write
  `p != nil and owns p from a`.
- `owns p`: the same from an unknown allocator, so `p` can't be freed. It can also be the address of a
  [local variable](#addresses-of-variables), of a [field](#addresses-of-fields) or of an
  [element](#lending-an-element-or-a-part), and a slice can be just a part of another one.
- `p in a`: `p` can be used until `a` is reset. It's `nil`, an empty string, immutable static data such as a string
  literal, or it points to memory allocated from `a` since its last reset. It never allows `free`. Pointers read from such
  memory are `in a` too, and only pointers which are `in a` can be stored there. The address of a global variable isn't
  `in a`. `p` can also be a structure or an array, then it holds for all pointers in them, see [below](#structures-in-an-arena).
- `p via x`: `p` points to memory reachable from `x`, that is where it's possible to get from `x` through any number of pointers.
  It can be `x` itself, `x.next.next`, the address of a field `&x.next.value` or a part of a string `x.name[1:]`. `p` can be used
  as long as this memory is valid, and it can also be `nil`, an empty string or immutable static data. `x` isn't an allocator. In
  `ensures` it must be
  a [live parameter](#returning-a-pointer-from-a-live-parameter) or
  [memory which the caller gets](#returning-a-pointer-to-memory-which-the-caller-gets), in an invariant it can also be
  [owned](#owned-memory-in-a-loop). `via` can't be used in `requires`, `borrows` and predicates. `p` can also
  be a structure or an array, then it holds for all pointers in it.
- `live p`: the caller keeps memory to which `p` points live during the whole call, like for
  [live parameters](#live-parameters). In `requires` and `borrows` it can be used only for a value behind an owned pointer,
  such as `live p^`, see [below](#live-values-behind-an-owned-pointer). `p` can also be a structure or an array.
- `each x in xs: A`: `A` holds for every element `x` of the slice, the dynamic array or the fixed array `xs`, see
  [below](#assertions-about-elements). Several assertions must be in parentheses. When `A` contains `owns`, each element has its
  own memory, see [owned elements](#owned-elements).
- `each x in xs[i:j]: A`: only for the elements from `i` to `j`.
- `arena(a)`: nobody else uses `a`, so `free_all(a)` is allowed, see [below](#arenas).
- `A and B`: both hold and no memory is owned by both, see [below](#and).
- `A or B`: `B` holds when `A` doesn't. `A` can be only a comparison or a boolean, see [below](#or).
- `A ==> B`: when `A` holds, `B` holds. `A` can be only a comparison, a boolean, or several of them joined by `and`, see
  [below](#implication).
- `==`, `!=`: a pointer, a slice, a dynamic array, a string or an enumeration with `nil`, two pointers of the same type,
  or a string with `""`. An empty slice doesn't have to be `nil`.
- `==`, `!=`, `<`, `<=`, `>`, `>=`: two integers, for example `s.len <= 8` or `return < len(xs)`, see [below](#numbers).
- `x`, `!x`: the boolean `x` is `true` or `false`.
- `name(...)`: a predicate declared in the same package. When it uses itself or a predicate declared later, `owns` of
  a pointer must precede that use, or it must be in [`each`](#each-in-predicates) about a slice or a dynamic array.
  Allocators in a predicate must be its parameters.

An assertion can read only memory which it owns thanks to a preceding `owns`. So `owns n from a and list(n.next, a)` is
fine, but `list(n.next, a) and owns n from a` can't read `n.next`.

### Names

A name means the same as in Odin at the same place, and its value is the one from the moment when the assertion holds: from the
call in `requires`, from the return in `ensures` and from the beginning of an iteration in an invariant. When that isn't enough,
it's possible to say exactly what is meant:

- `param(x)` is the parameter `x`, even when a local variable hides it in the body. After the usual `n := n` the invariant is
  `n via param(n)`, where only the first `n` is the local variable.
- `return(x)` is a named result, `return(0)` is the first result and `return(1)` the second one. `return` alone is short for
  `return(0)`. Results without names can't be used in invariants.
- `index(x)` is the index of the element with which the loop `for x in xs` continues. It can be used only in invariants of the
  loop, see [owned elements](#owned-elements).
- `old(p^)` is the value which was behind the pointer when the procedure was called. It means the same in `ensures` and in
  invariants, it's never the value from before the loop or from the previous iteration. See [below](#values-from-before-the-call)
  where it can be used.

```
next_word :: proc(rest: ^string) -> string {
	s := rest^
	i := strings.index_byte(s, ' ')
	if i < 0 {
		rest^ = ""
		return s
	}
	rest^ = s[i + 1:]
	return s[:i]
}
```

```
proc next_word:
    borrows owns rest and live rest^
    ensures return via old(rest^)
```

When `rest^` is `"one two"` at the time of the call, the procedure returns `"one"` and leaves `"two"` in `rest^`. So the result
isn't in `rest^`, but in `old(rest^)`. `old` isn't needed for a parameter itself, because parameters can't be changed in Odin.
It can contain only parameters and values behind them, a hidden parameter is written as `old(param(rest)^)`.

A more precise name would be `at_proc_start`. `old` is used because other verifiers and languages, such as Dafny, Viper and
Eiffel, call it so too.

### `and`

Memory has only one owner, so `owns p from a and owns q from a` also means that `p` and `q` are different blocks. Without
it, `free(p, a)` followed by `free(q, a)` could free the same block twice. For the same reason
`owns n from a and list(n.next, a)` means that `n` isn't in the rest of the list.

This applies only to `owns`, `arena` and predicates which contain them. `in`, `via`, `live`, comparisons and booleans own nothing:

- `p in a and q in a`: `p` and `q` can be equal.
- `owns p from a and p != nil`: both parts are about `p`, only the first one owns it.
- `owns p from a and owns p from a`: never holds.
- `arena(a) and arena(b)`: `a` and `b` are different arenas.

Several `requires` and `borrows` of a procedure mean the same as one with `and`, so their order matters too. So do several
`ensures` and several invariants of a loop.

### `or`

When `A` holds, `A or B` says nothing about `B`. So `n == nil or owns n from a` means that either `n` is `nil` and nothing
is owned, or `n` isn't `nil` and it's owned.

The verifier continues separately for each possibility, so it must be able to tell them apart. A comparison or
a boolean can be decided, ownership can't: nothing in a running program says which part of `owns p from a or owns q from a` holds, so
neither pointer could be freed. That's why `owns`, `in`, `live`, `arena`, predicates and `and` can't be on the left
side.

There can be more possibilities, all but the last one must be comparisons or booleans: `p == nil or p == q or owns p from a`.

### Implication

`A ==> B` means that when `A` holds, `B` holds. It says nothing about the case when `A` doesn't hold. So a contract can depend
on a parameter or on another result:

```
base :: proc(path: string, new := false, a := context.allocator) -> string {
	res := path[strings.last_index(path, "/") + 1:]
	return strings.clone(res, a) if new else res
}

create :: proc(a: Allocator) -> (n: ^Node, ok: bool) {
	n = new(Node, a)
	return n, n != nil
}
```

```
proc base:
    ensures !new ==> return via path
    ensures new ==> owns return from a

proc create:
    ensures ok ==> owns n from a
```

After `base(path)` the caller knows that the result is a part of `path`, after
`base(path, true, a)` it can free the result. After `n, ok := create(a)` the caller can free `n` only where `ok` was checked.
In a loop which frees `n` the invariant can be `!is_freed ==> owns n from a`.

An error or another enumeration can be used in the same way, `nil` is its zero value, so there was no error:

```
create :: proc(a: Allocator) -> (n: ^Node, err: runtime.Allocator_Error) {
	n = new(Node, a) or_return
	n.value = 1
	return
}
```

```
proc create:
    ensures err == nil ==> owns n from a
```

Assertions can't distinguish other values of the enumeration. The program can compare them: `err == .None` says the same
as `err == nil`.

- `==>` binds weaker than `and` and `or`, so `n != nil ==> owns n from a and nodes(n.next, a)` needs no parentheses. But they
  are needed in `owns b and (err == nil ==> owns n from a)`.
- `ok and err == nil ==> owns n from a` says something only when both conditions hold. `or` can't be on the left side.
- `A ==> B` is the same as `!A or B`. For `nil` it's better to write `n == nil or owns n from a`, for booleans and errors `==>`.
- There is no `else`, the other case is another line with the opposite condition as in `base`.

### Numbers

```
Stack :: struct {
	data: [CAPACITY]int,
	len:  int,
}

CAPACITY :: 8

push :: proc(s: ^Stack, x: int) -> bool {
	if s.len >= CAPACITY {
		return false
	}
	s.data[s.len] = x
	s.len += 1
	return true
}

find :: proc(xs: []int, x: int) -> int {
	for y, i in xs {
		if x == y {
			return i
		}
	}
	return -1
}
```

```
proc push:
    borrows owns s and 0 <= s.len and s.len <= CAPACITY
    ensures old(s.len) <= s.len

proc find:
    ensures return == -1 or (0 <= return and return < len(xs))
```

Integers with at most 64 bits can be compared. Both sides can be:

- a parameter, a result, a variable or a field, also in `old(...)`, and `index(x)`,
- a decimal number, also a negative one,
- `len(xs)` of a slice, a string or an array. `len` is always the builtin one, even when the package has its own procedure with
  this name,
- an integer constant of the package or of the procedure and `N` from a generic parameter, such as `$N` in `^Ring($N, $T)`. Contracts
  of library procedures can't use constants, only `N`.

The types must be the same as in Odin, `int` can't be compared with `u8`. There can't be any arithmetic in assertions, and
`0 <= i < n` is written as `0 <= i and i < n`.

- Memory is read in the same way as elsewhere: `s.len` can be read through a pointer only when `owns s` precedes.
- A called procedure can change numbers in memory, even when it has the memory only as a [live parameter](#live-parameters). So after
  the call only what `ensures` or `borrows` promise is known about them. When the caller needs the original value, the contract must
  say `s.len == old(s.len)`.

What the verifier knows about arithmetic in the program:

- It knows the exact result of `x + y` and `x - y` when it's proved that the result fits in its type. It's enough that it isn't greater
  than another value of the same type, for example the length of a slice: after `i < len(xs)` the result of `i + 1` always fits.
  Otherwise the result could overflow and nothing is known about it. `int` has 32 or 64 bits depending on the target, so 32 are
  assumed.
- It knows nothing about results of `*`, `/`, `%` and other operations.
- The same operation with the same operands always has the same result, even when it isn't known which one.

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
`owns p` without an allocator is lost too, because the memory could be from `a`.
Memory from another allocator `b` stays live only when `b` is known to be a different arena. Different values of
`Allocator` can use the same arena, so it's known only when `b` can be used independently: it's another parameter, or
`arena(b)` is owned too. An allocator read from a structure isn't enough.

`owns p from a` becomes `p in a` when it's needed, for example when `p` is stored to memory which is `in a`. It can't be
reversed and `p` can't be freed separately anymore. Everything `p` points to must be `in a` too, so blocks owned by its
fields are converted with it. Whole lists, trees and arrays with owned elements are converted at once, when it follows from
the definition of the predicate or from `each` that everything reachable is from `a`, see
[below](#moving-elements-to-an-arena).

The verifier doesn't remember contents of memory which is `in a`, because other pointers can change it. Two reads of
`n.child` can give different values, so a check for `nil` must use a local variable when `-check-nil` is on or when
a contract needs the result. An allocator can be stored to such memory, but it can't be used after it's read back.

### Structures in an arena

```
Item :: struct {
	name:  string,
	tags:  [2]string,
	count: int,
}

make_item :: proc(name: string, a: Allocator) -> Item {
	return {name = strings.clone(name, a), count = 1}
}

rename :: proc(item: ^Item, name: string) {
	item.name = name
}
```

```
proc make_item:
    ensures return in a

proc rename:
    requires name in context.allocator
    borrows owns item and item^ in context.allocator
```

For a structure `return in a` means the same as `return.name in a`, and likewise for `return.tags`. It holds for all pointers,
slices and strings in it, also in nested structures and fixed arrays. There can be numbers too, it says nothing about them.

- The structure itself is a value and doesn't have to be in the arena. `item^ in context.allocator` in `rename` is only about what
  the structure contains, memory for `item` is described by `owns item`.
- For a structure without pointers such an assertion is an error, except for
  [generic procedures and predicates](#generic-structures).
- When it contains a type which the verifier doesn't know, for example a map, it can't be proved.

### Allocators from `context`

```
Allocator :: runtime.Allocator

make_node :: proc() -> ^Node {
	return new(Node)
}

show_names :: proc(names: []string) {
	for name in names {
		line := strings.concatenate({name, "\n"}, context.temp_allocator)
		_ = line
		free_all(context.temp_allocator)
	}
}

use :: proc(a: Allocator) {
	n := make_node()
	defer free(n)
	context.allocator = a
	m := make_node()
	free(m, a)
}
```

```
proc make_node:
    ensures return == nil or owns return from context.allocator

proc show_names:
    borrows arena(context.temp_allocator)
    loop 1:
        invariant arena(context.temp_allocator)

proc use:
```

`context.allocator` and `context.temp_allocator` can be used in contracts like two more parameters of every procedure, except
for those which have no `context`, such as `proc "contextless"`. The caller passes its current ones. In `requires`, `borrows`
and `ensures` they mean the values at the time of the call, even when the procedure changes them. In invariants they mean the
current ones.

A change such as `context.allocator = a` holds until the end of the block. Deferred statements use the allocator from the
place where `defer` is, so `defer free(n)` above frees `n` with the original one.

A procedure which resets `scratch` doesn't know whether the caller passed `context.temp_allocator` as `scratch`, or even
`context.allocator`. So what it knows depends on its contract:

- When the contract doesn't mention `context.allocator`, it may be the same arena as `scratch`. The procedure can allocate
  from it, but `free_all(scratch)` loses this memory too.
- When the contract mentions it, the caller must pass another arena, as with any other parameter.

The same applies to `context.temp_allocator`. In this example the result survives the reset, because `ensures` mentions
`context.allocator`:

```
build :: proc(scratch: Allocator) -> string {
	name := strings.clone("name", scratch)
	res := strings.concatenate({name, name})
	free_all(scratch)
	return res
}
```

```
proc build:
    borrows arena(scratch)
    ensures owns return from context.allocator
```

So `build(context.temp_allocator)` is fine and `build(context.allocator)` is an error. When there is nothing else to say
about `context.allocator`, for example in a procedure which only calls `build` and frees the result,
`requires nil in context.allocator` is enough. `nil` is in every allocator, so it only mentions it.

`main` and procedures with `@(test)` own `arena(context.temp_allocator)` from the beginning and their `context.allocator` is
another arena. They can't have `requires`, so it isn't written anywhere. A loop still needs the invariant:

```
main :: proc() {
	for _ in 0 ..< 3 {
		show_names({"a", "b"})
		free_all(context.temp_allocator)
	}
}
```

```
proc main:
    loop 1:
        invariant arena(context.temp_allocator)
```

When another procedure calls `main`, it must own the arena and it loses it.

### Guards of the temporary allocator

```
with_slash :: proc(path: string, a: Allocator) -> string {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD(ignore = a == context.temp_allocator)
	line := strings.concatenate({path, "/"}, context.temp_allocator)
	return strings.clone(line, a)
}
```

```
proc with_slash:
    borrows arena(context.temp_allocator)
    ensures owns return from a
```

At the end of the block the guard frees everything which was allocated from `context.temp_allocator` since the guard. The
verifier treats it as `free_all(context.temp_allocator)` deferred there, so the arena must be owned and older memory from it
can't be used after the block either.

The arena is needed even though the guard keeps older memory: `a` can be another `Allocator` which gets its memory from the
temporary one, for example `mem.Tracking_Allocator`. Then `ignore` is `false` and the result would be freed at the end of the
block. With `arena(context.temp_allocator)` the caller must pass a different arena.

After `free_all(context.temp_allocator)` between the guard and the end of the block the program can fail there on an `assert`
from `base:runtime`. So `-disable-assert` can't be used in that case.

## Procedures

- `requires` must hold when the procedure is called, `ensures` when it returns and `borrows` in both cases. Statements
  deferred by `defer` are executed before the return.
- Contracts apply to default values of parameters too. The body can't rely on them, the caller can pass anything else.
- Results can be used in `ensures` and invariants, see [names](#names).
- Pointers, strings and slices in parameters which aren't mentioned by `owns`, `in` or a predicate in `requires` or
  `borrows` must be live during the whole call, see [below](#live-parameters).
- No other way can lead from the arguments to memory of a parameter with `#no_alias`, see [below](#parameters-with-no_alias).
- Nested procedures are written as `outer.inner`.
- The body of a `trusted proc` isn't verified and the procedure is reported as unproved.
- `main` and procedures with `@(init)`, `@(fini)` or `@(test)` can't have `requires` or `borrows`.

### Library procedures

Contracts of procedures from `base`, `core` and `vendor` are written to a separate directory, which is passed by
`-contracts:<directory>`. The path determines the package: `core/strings.proof` belongs to `core:strings`,
`core/unicode/utf8.proof` to `core:unicode/utf8`.

```
trusted proc trim_space:
    ensures res via s

trusted proc has_prefix:
```

Names of parameters and results are in the source code of the library. In a group of procedures, for example
`strings.builder_make`, the contract belongs to the one which is really called, its name is in the message. Only
`trusted proc` can be there, predicates can't be used yet. A contract which comes with the verifier can't be replaced.

The contract is trusted, so when it isn't true, the verifier accepts wrong programs too. Even an empty contract promises
something, and for every call:

- The procedure frees nothing it was given and doesn't use memory which may not be live.
- It stores no pointers to memory from parameters and keeps no pointer from parameters after it returns.
- It doesn't reset any arena, not even `context.temp_allocator`.

`owns res from allocator` promises that `res` is a whole block. It isn't true for `strings.split_n`, because it can return
only a part of the allocated slice. Procedures which write to `^strings.Builder` need `borrows owns b and owns b.buf`, because
a builder contains a [dynamic array](#dynamic-arrays).

The contract of a [generic procedure](#generic-procedures) is also written only once and it's used for all types:

```
trusted proc clone:
    ensures owns return from allocator and each x in return: x via a

trusted proc sort:
    borrows owns data and each x in data: live x
```

```
sorted :: proc(names: []string, a: Allocator) -> []string {
	res := slice.clone(names, a)
	slice.sort(res)
	return res
}
```

```
proc sorted:
    ensures owns return from a and each x in return: x via names
```

`slice.sort` moves the elements, so the caller must own the slice, even if it contains only numbers.

### Variadic parameters

```
longest :: proc(first: string, others: ..string) -> string {
	res := first
	for other in others {
		if len(other) > len(res) {
			res = other
		}
	}
	return res
}

use_longest :: proc(name: string, names: []string) -> string {
	return longest(name, ..names)
}
```

```
proc longest:
    ensures live return
    loop 1:
        invariant live res

proc use_longest:
    ensures live return
```

`others` is an ordinary slice `[]string` in the contract and in the body. `f(1, 2)` means the same as `f({1, 2})`, `f()` passes an
empty slice and `f(..xs)` passes `xs`.

The slice with separate arguments is on the stack of the caller and it's gone after the call. So the result can't be borrowed
from it: `longest(name, name)` can't be verified yet, `longest(name, ..names)` can.

### Live parameters

```
total_size :: proc(n: ^Node) -> int {
	if n == nil {
		return 0
	}
	return n.size + total_size(n.next)
}
```

```
proc total_size:
```

The contract says nothing about `n`, so the caller guarantees that `n` and everything reachable from it is live during
the whole call. The procedure can't free it, return it as `in a` or read it in an assertion. It can store only numbers,
booleans, enumerations and structures of them there, so the caller knows that pointers haven't changed.

The caller can pass an owned block, memory which is `in a`, or its own live parameter. It can't be memory which the same
call takes over: from an allocator for which it needs `arena`, or a block which it needs to own. A predicate must say
about all pointers in its memory that they are live. For `Node` with `next: ^Node` and `name: string`
`n == nil or (owns n from a and list(n.next, a))` isn't enough, `n.name in a` is missing.

The callee can change numbers, booleans and enumerations. When a predicate depends on those in its memory, such as
`n.is_freed ==> n.data == nil`, the caller must prove it again after the call.

Each field of a structure passed by value is considered separately: with `requires owns pair.first from a` only
`pair.second` is live.

### Returning a pointer from a live parameter

```
find :: proc(first: ^Node, name: string) -> ^Node {
	for n := first; n != nil; n = n.next {
		if n.name == name {
			return n
		}
	}
	return nil
}
```

```
proc find:
    ensures return via first
    loop 1:
        invariant n via first
```

In `ensures` `via` must be followed by a live parameter, its field, such as `view.node`,
[`old`](#live-values-behind-an-owned-pointer), or [memory which the caller gets](#returning-a-pointer-to-memory-which-the-caller-gets).
With just `ensures live return` the result could be from `name` too, so the caller
couldn't use it after memory of `name` is lost.

What the caller knows about the result depends on where the argument `first` is:

- With `first in a` the result is also `in a`.
- When `first` is from a live parameter of the caller, the result is from the same one.
- When `first` is owned, directly or by a predicate, the result is borrowed from that memory.

A borrowed pointer can be read, passed as a live parameter, and numbers, booleans, enumerations and structures of them
can be stored through it. Pointers read through it are borrowed too. It can't be freed and no pointers can be stored
through it, not even `nil`.

The verifier doesn't know which node was found, so the pointer can't be used after any part of the memory reachable from
`first` at the time of the call

- is freed or moved to an arena, or the arena it's from is reset,
- is taken over by a call, even with `borrows`, or by invariants of a loop,
- gets another pointer stored to it. Memory outside of the list could be read through `found.next` then.

```
found := find(first, "x")
if found != nil {
	found.value = 1
	free(first, a)
	found.value = 2 // error, `first` could have been found
}
```

When a borrowed pointer must be `in a`, for example in a result or when it's stored to memory which is `in a`, everything from
which it's borrowed is moved to `a`. All of it must be whole owned memory from `a`, or `in a` already.

In a loop a borrowed pointer can be used without an invariant, unless the invariants own the memory from which it's
borrowed.

### Live values behind an owned pointer

Some procedures return a piece of a text and move a variable of the caller to the rest. `gmatch` in `core:text/match` works
like this, simplified:

```
next_char :: proc(rest: ^string) -> string {
	s := rest^
	if len(s) == 0 {
		return ""
	}
	rest^ = s[1:]
	return s[:1]
}

count_chars :: proc(s: string) -> int {
	rest := s
	count := 0
	for len(rest) > 0 {
		c := next_char(&rest)
		if c != " " {
			count += 1
		}
	}
	return count
}
```

```
proc next_char:
    borrows owns rest and live rest^
    ensures return via old(rest^)

proc count_chars:
    loop 1:
        invariant rest via s
```

`live rest^` in `borrows` says that the caller keeps the text to which `rest^` points live during the whole call. So
`next_char` owns only the variable with the string, not the text itself: it can change `rest^`, but it can't free the text.
Without this assertion the contract couldn't be written:

- Without `owns rest`, `rest` is a [live parameter](#live-parameters), so no string can be stored through it.
- With just `borrows owns rest` it isn't known whether the text is live. `next_char` couldn't read it and `count_chars`
  couldn't use `c` or `rest`.
- `rest^ in a` needs an allocator, which the procedure doesn't have, and the text doesn't even have to be from an arena.

It can't hold automatically for everything behind `owns`. A procedure which frees a list and has `ensures owns list` leaves
a pointer to freed memory in `list.first`.

- `requires live p^`: memory to which pointers in `p^` point, and everything reachable from it, is live during the whole
  call. The same rules as for a live parameter apply, the procedure can't free it or store pointers there.
- `borrows live p^`: also, when the procedure returns, pointers in `p^` point to some memory which the caller keeps live during
  the whole call, or they are `nil` or static. With just `requires` the caller knows nothing about the new pointers.
- `p^ via old(p^)` in `ensures`: when the procedure returns, pointers in `p^` point to the same memory as at the time of the call.
- `owns p` must precede, because the assertion reads `p^`. `live` can't be used in predicates.

The caller knows the same about the result and about the new `rest^` as if the procedure returned them from a live
parameter: they are borrowed from the memory to which `rest^` pointed at the time of the call, because `next_char` got no other
live memory. This is therefore an error:

```
bad_count :: proc(s: string, a: Allocator) {
	rest := s
	c := next_char(&rest)
	delete(s, a)
	if c == "x" { // error, `c` is a part of `s`
		return
	}
}
```

```
proc bad_count:
    requires owns s from a
```

For a structure `live matcher^` talks about all fields at once, but it doesn't tell them apart. When any part of that memory
is lost, neither the result nor any of the fields can be used. On the other hand, the procedure can move pointers between
the fields. When fields must be told apart, each one is written separately:

```
proc next_match:
    borrows owns matcher and live matcher.text and live matcher.pattern
    ensures return via old(matcher.text) and matcher.text via old(matcher.text)
    ensures matcher.pattern via old(matcher.pattern)
```

The same is needed when the procedure has another live parameter. With just `borrows live rest^` the new `rest^` could be from
it too, so it couldn't be used after that memory is lost:

```
proc skip_prefix:
    borrows owns rest and live rest^
    ensures rest^ via old(rest^)
```

When the other argument is a slice literal, for example `skip_any(&rest, {"a", "b"})`, there must be only `requires live rest^`
instead of `borrows live rest^`. The literal is on the stack, so nothing from it can be left.

A loop which calls `next_char` on a variable from a parameter needs both in its invariant: `owns rest and live rest^`. With
more live parameters `rest^ via old(rest^)` is more precise.

### Returning a pointer to memory which the caller gets

```
add_name :: proc(b: ^strings.Builder, name: string) -> string {
	start := len(b.buf)
	strings.write_string(b, name)
	return string(b.buf[start:])
}

two_names :: proc() {
	b := strings.builder_make()
	defer strings.builder_destroy(&b)
	name := add_name(&b, "Eva")
	other := add_name(&b, "Adam") // `b.buf` could have moved
	if name == other { // error
		return
	}
}

get_or_insert :: proc(list: ^List, value: int, a: Allocator) -> ^Node {
	for n := list.first; n != nil; n = n.next {
		if n.value == value {
			return n
		}
	}
	n := new(Node, a)
	if n != nil {
		n.value, n.next = value, list.first
		list.first = n
	}
	return n
}
```

```
proc add_name:
    borrows owns b and owns b.buf
    ensures return via b.buf

proc two_names:

proc get_or_insert:
    borrows owns list and nodes(list.first, a)
    ensures return via list
    loop 1:
        invariant n via list
```

In `ensures` `x` in `p via x` can also be memory which the caller gets back by `borrows` or which it gets by `ensures`. It means
the value at the time of the return: `write_string` could have moved `b.buf` to a new block, the result is in this one.

The caller has the result borrowed from `x` and the same rules hold for it as when it's borrowed from a
[live parameter](#returning-a-pointer-from-a-live-parameter). So `name` can't be used after another `add_name`, and the node from
`get_or_insert` can't be used after the list or its part is freed, taken over by another call, or gets another pointer.

- The result must be in memory which `ensures` or `borrows` return by assertions about `x` or about something in it, such as
  `owns list` and `nodes(list.first, a)` for `x` equal to `list`. When it can be in other memory, it's an error of the procedure.
  When no assertion is about `x`, the contract is refused.
- All pointers in memory to which the result points must be live and in that memory too. If the predicate for `n.name` says
  `n.name in a`, memory from `a` also belongs to `list`.
- `x` can be another result: `ensures nodes(first, a) and last via first`.
- A narrower `x` is more precise. `return via b.buf` can't be the builder itself and `return via list.first` can't be the list. For
  the second one a loop needs a variable, `first := list.first` and `invariant n via first`, because an invariant can't read
  `list.first` after `via`.
- When `x` is a structure of which one part is owned and another one only live, the result can be from both. The caller can't use
  it after it loses any of them.
- When `x` is only live by `borrows live rest^`, it must still be `old(rest^)`, see [above](#live-values-behind-an-owned-pointer).

### Values from before the call

```
push :: proc(list: ^List, n: ^Node) {
	n.next = list.first
	list.first = n
}

two_variables :: proc() -> int {
	list: List
	a, b: Node
	push(&list, &a)
	push(&list, &b)
	return a.value + b.value
}

clear_list :: proc(list: ^List) {
	list.first = nil
}
```

```
proc push:
    requires owns list and owns n and (list.first == nil or owns list.first)
    ensures owns list and owns n and list.first == n and n.next == old(list.first)
    ensures n.next != nil ==> owns n.next and n.next.next == old(list.first.next)

proc two_variables:

proc clear_list:
    requires owns list and owns list.first
    ensures owns list and owns old(list.first)
```

`n.next == old(list.first)` says that `n.next` is the node which `list.first` pointed to when `push` was called. Without it
`two_variables` would be rejected: after the second call it would own `b.next`, but it wouldn't know that it's `&a`, so the
ownership of `a` would be missing at its end.

- `old` can be in comparisons, as a boolean (`old(list.is_shared) ==> ...`), after `owns`, in arguments of predicates and on the
  right side of `via`, but only in `ensures` and invariants.
- `owns old(list.first)` returns memory which nothing else names after the call, like in `clear_list`.
- It can read only memory which `requires` or `borrows` own directly by `owns`. After `requires nodes(list.first, a)` there can be
  `old(list.first)`, but not `old(list.first.next)`.
- When the memory is owned only sometimes, `ensures` need the condition too. That's why `n.next != nil` precedes
  `old(list.first.next)`.
- It's only a value. `return == old(list.first)` doesn't say that the memory is still live, that needs `owns` as well.
- `borrows owns n` says nothing about fields of `n` after the call, even when the procedure doesn't change them. When callers
  need them, the contract must say `n.next == old(n.next)`.
- `old(x)` can't be followed by a field: `old(list.first.next)` is a value from before the call, the current value of a field of the
  old node can't be written yet. Allocators can't be in `old` either.

### Parameters with `#no_alias`

```
set :: proc(#no_alias a: ^int, b: ^int) -> int {
	a^ = 1
	b^ = 2
	return a^
}

use_set :: proc() {
	x, y: int
	set(&x, &y)
	set(&x, &x) // error
}

push :: proc(#no_alias n: ^Node, list: ^List) {
	n.next = list.first
	list.first = n
}

push_twice :: proc() {
	list: List
	n: Node
	push(&n, &list)
	push(&n, &list) // error, `list.first` leads to `n` too
}
```

```
proc set:

proc use_set:

proc push:
    borrows owns n and owns list
    ensures list.first == n and n.next == old(list.first)

proc push_twice:
```

`#no_alias a` promises the compiler that during the call nothing gets to memory of `a` other than through `a`. When it isn't true,
an optimized program can compute wrong results: `set(&x, &x)` would return 1 with `-o:speed`, see
[quirks of Odin](odin.md#no_alias).

Nothing is written in the proof, the promise is in the code. The verifier checks it at each call, for each such parameter separately:

1. When the argument is `nil` or empty, there is nothing to check. An empty dynamic array can have some capacity, so for it only
   `nil` counts.
2. Otherwise the caller must own its memory. It's only what the parameter itself points to: one node for `^Node`, elements of the
   slice for `[]int` and only the header, not the elements, for `^[]int` or `^[dynamic]int`.
3. Everything else reachable from the arguments must be live even without this memory. It includes pointers inside of it, so
   `n.next` can't lead back to `n`.

The called procedure knows nothing about it and can have any contract. It's checked in the caller, because even owned memory can
have two names: in `push_twice` `n` has one owner, but after the first call `list.first` points to it too.

A pointer which may lead anywhere is an error too. The contract of the caller must say more:

```
count :: proc(#no_alias list: ^List) {
	list.count += 1
}

update :: proc(list: ^List) {
	count(list)
}
```

```
proc count:

proc update:
    borrows owns list
    requires live list.first
```

Without `live list.first` the call `count(list)` would be an error, because `list.first` could lead back to `list`.

- A live parameter or memory which is `in a` can't be passed as a `#no_alias` argument. A live parameter can be the address of
  a global variable which the called procedure uses by its name. A string literal can't be passed either.
- A call is refused even when the other way wouldn't be used or when it would be used only for reading. Contracts don't tell it.
- [Built-in procedures](#dynamic-arrays) such as `append` have their own rules.

### Generic procedures

```
store :: proc(x: $T, a: Allocator) -> ^T {
	p := new(T, a)
	if p != nil {
		p^ = x
	}
	return p
}

release :: proc(x: $T, a: Allocator) {
	when size_of(T) == size_of(rawptr) {
		free(x, a)
	} else {
		delete(x, a)
	}
}

use :: proc(name: string, a: Allocator) {
	number := store(1, a)
	text := store(name, a)
	_, _ = number, text
	release(make([]int, 3), context.allocator)
	release(new(int), context.allocator) // error, `new` could return `nil`
}
```

```
proc store:
    requires x in a
    ensures return in a

proc release:
    requires owns x from a

proc use:
    requires name in a
```

The contract is written only once, but the body is verified separately for each use with different types. So `store` is verified
for `T = int` and for `T = string`, `release` for `T = []int` and for `T = ^int`. Only the branch of `when` chosen for these
types is used. Errors say for which types the proof failed, for example `with T = ^int: ...`. When it fails at the same place for
several types, it's reported once.

- `owns x` means the same as if the type was written directly. So `release` can get a slice which is `nil`, but not a pointer
  which is `nil`.
- `x in a`, `x via y` and `live x` always hold when the type of `x` contains no pointers. Otherwise `store(1, a)` couldn't be
  called. Outside of generic procedures and [predicates](#generic-structures) such an assertion is an error, because it says
  nothing.
- `owns x` is refused for a number or a structure.
- `$N` can be used in the contract like any other parameter, `$T: typeid` can't.
- A procedure which nobody calls in the package isn't verified. The summary lists it as `generic and never called`.
- Loops are numbered by the source code, even those in a branch of `when` which isn't used.

### Generic structures

```
Node :: struct($T: typeid) {
	value: T,
	next:  ^Node(T),
}

List :: struct($T: typeid) {
	first: ^Node(T),
}

push :: proc(list: ^List($T), value: T, a: Allocator) {
	n := new(Node(T), a)
	if n != nil {
		n^ = {value, list.first}
		list.first = n
	}
}

destroy :: proc(list: ^List($T), a: Allocator) {
	for list.first != nil {
		n := list.first
		list.first = n.next
		free(n, a)
	}
}

two_lists :: proc(name: string, a: Allocator) {
	numbers: List(int)
	push(&numbers, 1, a)
	destroy(&numbers, a)
	names: List(string)
	push(&names, name, a)
	destroy(&names, a)
}
```

```
predicate nodes(n: ^Node($T), a: Allocator):
    n == nil or (owns n from a and n.value in a and nodes(n.next, a))

proc push:
    requires value in a
    borrows owns list and nodes(list.first, a)

proc destroy:
    requires owns list and nodes(list.first, a)
    ensures owns list
    loop 1:
        invariant owns list and nodes(list.first, a)

proc two_lists:
    requires name in a
```

Types of parameters of a predicate are written the same way as in Odin: `^Node($T)`, `^Ring($N, $T)`, `[]$T`, `$T`, or a concrete
`^Node(int)`. `$T` is at the first use, others are only `T`, for example `predicate found(n: ^Node($T), value: T)`. Procedures
which aren't generic use generic predicates in the same way.

- The type is found from arguments. So `nodes(nil, a)` is an error, the same as calling a generic procedure with `nil`.
- The predicate is checked separately for each use with different types and errors say for which ones, for example
  `with T = int: ...`. The body of a generic predicate which nobody uses isn't checked.
- `n.value in a` always holds when `T` contains no pointers, the same as in generic procedures. So one predicate is enough for
  both `List(int)` and `List(string)`.
- `owns n.value from a` is refused for a number. A predicate with it can have the parameter `^Node([]$E)` and be used only for
  slices.
- Arguments in a proof can be only types and integers without names: `^Ring(4, int)`, not `^Ring(N = 4, T = int)`. The
  specialization `$L/List($T)` can't be there either, `List($T)` is enough.

There is only one contract for now, so values of all types are treated in the same way. With `n.value in a` strings from the list
can't be freed one by one, with `owns n.value from a` `List(int)` can't be used.

### Contradictory assumptions

Anything follows from a contradiction. With `requires p == nil and p != nil` even a procedure which frees `p` twice would
be accepted, because it can never be called. These contradictions are therefore errors:

- `requires` and `borrows` which can't hold together, such as `list(p, a) and owns p from a`, where `p` would have two
  owners.
- `ensures` of a `trusted proc` which can't hold together. Everything after its call would be accepted.
- `ensures` of a `trusted proc` or of a library procedure which contradict what is known at the call, if it happens on
  all paths there. On some paths it's fine: `ensures p != nil` is a good contract of a procedure which crashes when `p`
  is `nil`.
- A predicate without an end, such as `owns n from a and ring(n.next, a)`. It would need endless memory, `n == nil or`
  is missing. A circular list can't be described by a predicate yet.

The verifier looks for one case which isn't contradictory and unfolds up to 16 predicates in it. When it finds neither
such a case nor a contradiction, it reports that as `Unproved`.

Invariants aren't checked this way, because they are proved before the loop. The same holds for `ensures` of a verified
procedure: when they are contradictory, the procedure really never returns.

## Addresses of variables

```
push :: proc(list: ^List, value: int, a: Allocator) {
	n := new(Node, a)
	if n == nil {
		return
	}
	n.value, n.next = value, list.first
	list.first = n
}

two_values :: proc(a: Allocator) {
	list: List
	defer destroy(&list, a)
	push(&list, 1, a)
	push(&list, 2, a)
}
```

```
predicate nodes(n: ^Node, a: Allocator):
    n == nil or (owns n from a and nodes(n.next, a))

proc push:
    borrows owns list and nodes(list.first, a)

proc destroy:
    requires owns list and nodes(list.first, a)
    ensures owns list
```

A local variable whose address is used is a block which is owned from its declaration to the end of its block of code. It
has no allocator, so only `owns list` without `from` can take it over, and nobody can free it.

- When the block of code ends, even by `return` or `break`, the variable must be owned. If `push` had only `requires`, the
  end of `two_values` would be an error. Statements deferred in the same block are executed before that.
- Pointers to the variable can't be used afterwards. They can be stored to owned memory, but not to memory which is
  `in a` or to a global variable.
- `&list` can be passed as a [live parameter](#live-parameters) without any contract. Then only numbers can be stored
  through it.
- Results can be used in the same way, `push(&result, 1, a)` followed by `return` is fine.

The same holds for memory of a literal: `list := &List{}` declares also a variable without a name, which ends with the block
in which the statement is. In a loop each iteration uses the same memory, so the address can't be kept for the next one. A
literal in a condition such as `if sum(&List{}) == 0` or in a call lives until the end of that statement.

`owns p` can be used for memory from any allocator, so `push` can also get a `List` allocated by `new`. The caller has its
allocator again when the ownership returns and it's certain that the pointer is the same. In a loop with
`invariant owns p` the allocator is forgotten.

### Addresses of fields

```
State :: struct {
	list:  List,
	count: int,
}

add_to_state :: proc(state: ^State, a: Allocator) {
	push(&state.list, 1, a)
	state.count += 1
}
```

```
proc add_to_state:
    borrows owns state and nodes(state.list.first, a)
```

`push` needs `owns list`, so the field is taken out of `state` for the call and only the rest stays owned: messages and the
trace write it as `owns state without .list`. When the ownership returns, `state` is whole again.

- Until then `state` can't be freed, passed by `owns state` or read as a whole. Other fields can be used. If `push` had only
  `requires`, it would stay so.
- `&state.list` can't be freed, not even when it's the first field and `state` can be freed. So it never satisfies
  `owns p from a`.
- When `&state.list` is stored to memory which is `in a`, the whole `state` must be `in a`. If it's owned, it's converted.
- A field of memory which is `in a`, live, borrowed or in a global variable is the same kind of memory.
- `&state.list` counts as an access to `state`, although the program only computes the address. So `state` must be live there
  and can't be `nil`.

Assertions can't contain `&`. A loop which calls `push(&state.list, 1, a)` can have the invariant
`owns state and nodes(state.list.first, a)`. An invariant which owns only the field needs a variable: `list := &state.list`
and `invariant owns list`. The loop then can't use the rest of `state`, unless `state` is a local variable.

## Slices and strings

```
create :: proc(count: int, a: Allocator) -> []int {
	xs := make([]int, count, a)
	if len(xs) > 0 {
		xs[0] = 1
	}
	return xs
}

use :: proc(a: Allocator) {
	xs := create(5, a)
	sort(xs[1:])
	delete(xs, a)
}
```

```
proc create:
    ensures owns return from a

proc sort:

proc use:
```

`make` returns `nil` or a whole owned slice. `delete` frees only a whole slice, it does nothing for `nil`. The same holds
for strings, which are returned for example by `strings.clone`.

- `xs[i]`, `&xs[i]` and `xs[i:j]` are a part of `xs`. They are live as long as `xs` is: they can't be used after `xs` is
  freed, and when `xs` is `in a` or a live parameter, so are they. They can't be freed, but they can be
  [lent](#lending-an-element-or-a-part) to a procedure which needs `owns`.
- When a part or an address of an element is stored to memory which is `in a`, the whole slice must be `in a`. If it's owned,
  it's moved there.
- An empty part doesn't have to be `nil`: `delete(xs[:0], a)` would free the whole block. When a result should be passed to
  `delete`, the contract must therefore say `owns return from a`. An empty part doesn't satisfy it, `nil` does, because there is
  nothing to free.
- After `xs[i]` the verifier assumes that `i` is in bounds, because the program would end otherwise. An index which is always
  out of bounds is an error. [Other rules](#unchecked-bounds) hold for `#no_bounds_check`.
- `xs[i:j]` doesn't read memory, so `xs` doesn't have to be live there.
- `p[i]`, `p[i:j]` and `len(p)` for `p: ^[]T` or `p: ^string` mean `p^[i]`, `p^[i:j]` and `len(p^)`. They read the slice
  through `p`, so `p` must be live too and it can't be `nil`. Not even `p[:]` is an address: when `p^` changes later, the
  part stays as it was.
- In `p.xs[find(p)]` and `p.xs[find(p):]` the program can read `p.xs` again after the call. If the call changed it, the
  old pointer would be used with the new length, or the new slice would be used. That's why it's an error, unless `p.xs`
  surely stays the same. For memory which is `in a` it's never sure, so the index must be stored in a variable before:
  `i := find(p)`.
- `for &x in xs` is the same as using `&xs[i]`: `x` is live as long as `xs` is.
- Comparing two strings, also by `switch`, reads both of them, so they must be live. A comparison with `""` reads nothing.
- `copy(to, from)` reads elements of `from` and stores them to `to`, so both must be live, unless one of them is empty. When
  the elements contain pointers, the same rules hold as for assigning them one by one.
- `string(bytes)` isn't a copy, it's the same memory as `bytes`: only one of them can be freed and `string(bytes[:n])` is a
  part, which can't be freed. In `string(p.xs)[find(p):]` the program can read `p.xs` again too.

A procedure which returns only a part of its block can't promise `owns`, because the result can't be passed to `delete`. It can
move the block to the arena, the caller can then use the result until the arena is reset:

```
without_slash :: proc(path: string, a: Allocator) -> string {
	bytes := make([]u8, len(path), a)
	count := copy(bytes, path)
	if count > 0 && bytes[count - 1] == '/' {
		count -= 1
	}
	return string(bytes[:count])
}
```

```
proc without_slash:
    ensures return in a
```

### Unchecked bounds

With `#no_bounds_check` the program doesn't check bounds, so for `xs[i]` and `xs[i:j]` it must be proved that they are in bounds:

```
sum_first :: proc(xs: []int, n: int) -> (total: int) #no_bounds_check {
	assert(0 <= n && n <= len(xs))
	for i in 0 ..< n {
		total += xs[i]
	}
	return
}

last_positive :: proc(xs: []int) -> int #no_bounds_check {
	i := len(xs) - 1
	for i >= 0 && xs[i] <= 0 {
		i -= 1
	}
	return i
}
```

```
proc sum_first:

proc last_positive:
    ensures return < len(xs)
    loop 1:
        invariant i < len(xs)
```

- The directive can be at a procedure, a block or another statement, `#bounds_check` inside of it turns the check on again. The
  verifier follows the same rules as the compiler, see [what can be surprising](odin.md#no_bounds_check).
- Negative indices must be ruled out too, except for unsigned types. An index of type `u8` is always in bounds of `[256]T`.
- `assert(c)` promises that `c` holds after it, because the program ends otherwise. The same applies to `ensure`,
  `assert_contextless` and `ensure_contextless`. After `runtime.bounds_check_error_loc(loc, i, n)` it's known that
  `0 <= i and i < n`.
- An `assert` which always fails is an error, except for `assert(false)`, which says that the program can't get there. The
  verifier doesn't check that it's true.
- Operations on dynamic arrays, such as `pop` and `ordered_remove`, check bounds even with `#no_bounds_check`.

### Pointers in elements

The verifier doesn't remember values of elements. It only knows where pointers in them can be:

- In a slice which is `in a`, live or borrowed, the pointers are of the same kind and the same rules hold for them as for
  fields of structures.
- In a slice from `make` all of them are `nil` at first and the verifier remembers what was stored there. The slice can be
  passed as a [live parameter](#live-parameters) or made `in a` when the same holds for everything stored there.
- In a slice from `owns` in a contract or an invariant only what [`each`](#assertions-about-elements) says is known. Without it
  they can be read, but not used.

A pointer to an owned block which was stored to a slice can be used after it's read back only when some contract or invariant of
the procedure, or a contract of something it calls, talks about [ownership of such elements](#owned-elements). None of it matters
in an arena, where the invariant `parts in a` is enough:

```
split :: proc(s: string, count: int, a: Allocator) -> []string {
	parts := make([]string, count, a)
	for i := 0; i < len(parts); i += 1 {
		parts[i] = strings.clone(s[i:], a)
	}
	return parts
}
```

```
proc split:
    ensures return in a
    loop 1:
        invariant parts in a
```

### Assertions about elements

```
split_words :: proc(s: string, a: Allocator) -> []string {
	words := make([]string, len(s), a)
	start, count := 0, 0
	for i := 0; i < len(s); i += 1 {
		if s[i] == ' ' && count < len(words) {
			words[count] = s[start:i]
			start, count = i + 1, count + 1
		}
	}
	return words
}

count_empty :: proc(s: string, a: Allocator) -> int {
	words := split_words(s, a)
	defer delete(words, a)
	count := 0
	for word in words {
		if word == "" {
			count += 1
		}
	}
	return count
}
```

```
proc split_words:
    ensures owns return from a and each x in return: x via s
    loop 1:
        invariant owns words from a and each x in words: x via s

proc count_empty:
    loop 1:
        invariant words via words
```

The caller owns the slice, but not the strings in it: they are parts of `s`. So it can use them as long as `s` is live, even
after `delete(words, a)`. Without `each` it would know nothing about them and couldn't read them.

- Only one assertion belongs to `each`. In `each x in xs: live x and owns p` the part `owns p` is already outside, several
  assertions about an element must be in parentheses.
- Fields of structures can be used: `each n in nodes: (n.name via s and n.next in a)`. Nothing is known about fields which
  aren't mentioned. Memory to which an element points can't be read, so `live n.next.name` is an error.
- The same assertion must own the slice by a preceding `owns xs`. When a slice is live or `in a`, the same holds for its
  elements anyway. For a fixed array it's enough that it can be read: `each x in names: x in a`. `each x in names: live x` is the
  same as `live names`.
- Each part inside must be about the element. `each x in xs: live s` is an error, because it would always hold for an array
  without elements.
- In `requires` and `borrows`, `live x` is written instead of `x via s`, like [`live p^`](#live-values-behind-an-owned-pointer). The
  callee can move the elements, but it can't free the memory to which they point:

```
swap :: proc(xs: []string, i, j: int) {
	xs[i], xs[j] = xs[j], xs[i]
}
```

```
proc swap:
    borrows owns xs and each x in xs: live x
```

- With `each x in xs: x in a` only the elements are in the arena, not the slice. Owned blocks which are stored in the slice are
  moved there.
- `each` can also be in a predicate or in another `each`, see [below](#each-in-predicates).

### Owned elements

```
destroy :: proc(nodes: [dynamic]^Node, a: Allocator) {
	for n in nodes {
		free(n, a)
	}
	delete(nodes)
}

create :: proc(count: int, a: Allocator) -> [dynamic]^Node {
	nodes := make([dynamic]^Node, a)
	for _ in 0 ..< count {
		n := new(Node, a)
		if n == nil {
			break
		}
		if count := append(&nodes, n); count == 0 { // the allocation failed
			free(n, a)
			break
		}
	}
	return nodes
}

find :: proc(nodes: []^Node, value: int) -> ^Node {
	for n in nodes {
		if n.value == value {
			return n
		}
	}
	return nil
}

remove :: proc(nodes: ^[dynamic]^Node, i: int, a: Allocator) {
	free(nodes[i], a)
	ordered_remove(nodes, i)
}

use :: proc(a: Allocator) {
	nodes := create(5, a)
	if len(nodes) > 2 {
		remove(&nodes, 1, a)
	}
	if n := find(nodes[:], 3); n != nil {
		n.value = 4
	}
	destroy(nodes, a)
}
```

```
proc destroy:
    requires owns nodes from a and each n in nodes: owns n from a
    loop 1:
        invariant owns nodes from a and each m in nodes[index(n):]: owns m from a

proc create:
    ensures owns return from a and each n in return: owns n from a
    loop 1:
        invariant owns nodes from a and each n in nodes: owns n from a

proc find:
    ensures return via nodes

proc remove:
    borrows owns nodes and owns nodes^ and each n in nodes^: owns n from a

proc use:
```

`each n in nodes: owns n from a` means that each element owns its block, so they are all different. Inside there can also be
`or`, `==>`, comparisons and predicates: `each e in entries: (owns e.key from a and (e.is_used ==> owns e.node from a))`.
The slice or the array itself must still be owned by a preceding `owns`.

- **A part:** `each n in nodes[i:j]` is only about a part. A bound can be the same as in
  [comparisons of numbers](#numbers). `0 <= i <= j <= len(nodes)` must hold.
- **Elements in the code:** the verifier takes an element out by itself when the code uses it. When the whole is needed again, each
  element must be either untouched, or something must own its current value. So after `free(nodes[i], a)` something is missing
  until a new node is stored there or the element is removed.
- **Loops:** an invariant can use `i` from `for n, i in nodes` and `for i in 0 ..< len(nodes)`, it means the index which is
  next. When the code doesn't name it, it's `index(n)`. When the loop went through all elements, `index(n)` is
  `len(nodes)` after it, so nothing is left in `nodes[index(n):]`.
- **Without `each`:** a call or a loop which has only `owns nodes` can overwrite the elements, so the ownership of them is lost.
  It's an error only when something uses them later.
- **Reading:** an array of owned elements can be passed as a [live parameter](#live-parameters) and a loop can go through it with
  the invariant `nodes via nodes`. `each` must then say about all pointers in memory of elements that they are live, as with a
  predicate. It also can't depend on numbers and booleans in the elements, because the callee can change them.
- The callee can need less than what is known: `each n in nodes: (n == nil or owns n from a)` can get an array where all nodes
  are owned. After `borrows` the caller knows only what is written there, so without `from a` it couldn't free them anymore.
- `via` and `live` about the same elements must be in a separate `each` about all of them, such as
  `each e in entries: owns e.node from a and each e in entries: e.name via s`.
- `copy(nodes, others)` and `append(&nodes, ..others)` don't move ownership, it stays with the original pointers.

After a failed allocation only the elements which were already made are freed:

```
make_nodes :: proc(count: int, a: Allocator) -> (nodes: []^Node, err: runtime.Allocator_Error) {
	nodes = make([]^Node, count, a) or_return
	for &n, i in nodes {
		n, err = new(Node, a)
		if err != nil {
			for other in nodes[:i] {
				free(other, a)
			}
			delete(nodes, a)
			return nil, err
		}
	}
	return
}
```

```
proc make_nodes:
    ensures owns nodes from a and each n in nodes: owns n from a
    loop 1:
        invariant owns nodes from a and each m in nodes[:i]: owns m from a
    loop 2:
        invariant owns nodes from a and each m in nodes[index(other):i]: owns m from a
```

To know which elements are left, the verifier needs exact indices. Section [Numbers](#numbers) says when it knows the result of `i + 1`.

### Lending an element or a part

```
Table :: struct {
	buckets: [64]List,
}

add :: proc(t: ^Table, value: int, a: Allocator) {
	push(&t.buckets[uint(value) % len(t.buckets)], value, a)
}

sort :: proc(names: []string) {
	if len(names) < 2 {
		return
	}
	end := 0
	for i in 1 ..< len(names) {
		if names[i] < names[0] {
			end += 1
			names[i], names[end] = names[end], names[i]
		}
	}
	names[0], names[end] = names[end], names[0]
	sort(names[:end])
	sort(names[end + 1:])
}
```

```
predicate table(t: ^Table, a: Allocator):
    owns t from a and each list in t.buckets: nodes(list.first, a)

proc add:
    borrows table(t, a)

proc sort:
    borrows owns names and each x in names: live x
    loop 1:
        invariant owns names and each x in names: live x
```

`push` and the predicate `nodes` are from [addresses of variables](#addresses-of-variables). When the callee needs `owns list` or
`owns names`, the element or the part is taken out of the array for the time of the call, like a
[field of a structure](#addresses-of-fields). What `each` says about these elements is given away too. Messages and the trace write
it as `owns names without [0:end]`. As soon as the ownership returns, the array is whole again.

- Until it returns, only other elements can be used. It must be sure that they are different: `swap(&xs[i], &xs[j])`, where the
  callee needs to own both, is accepted only when `i != j` is known, for example inside of `if i != j`. The same holds for parts,
  `xs[:i]` and `xs[i:]` don't overlap.
- If `push` had only `requires`, the element would stay missing. Then the array couldn't be freed or passed as a whole.
- An element or a part can't be freed. `owns xs from a` therefore never holds for them, a procedure which should get them must have
  `owns xs` without `from`. Such a slice can be empty even when it isn't `nil`.
- After the call only what `ensures` or `borrows` say is known about elements of the part, nothing changes for the others.
- It works also for `push(&x, 1, a)` in `for &x in xs`, for a field of an element `&xs[i].list` and for `xs[:]` of a dynamic or fixed
  array. Elements of a slice which is `in a` or live can't be passed like this, because the procedure doesn't own them.

### `each` in predicates

```
Tree :: struct {
	value:    int,
	children: []^Tree,
}

destroy_tree :: proc(t: ^Tree, a: Allocator) {
	if t == nil {
		return
	}
	for c in t.children {
		destroy_tree(c, a)
	}
	delete(t.children, a)
	free(t, a)
}

sum :: proc(t: ^Tree) -> int {
	if t == nil {
		return 0
	}
	total := t.value
	for c in t.children {
		total += sum(c)
	}
	return total
}
```

```
predicate tree(t: ^Tree, a: Allocator):
    t == nil or (owns t from a and owns t.children from a and each c in t.children: tree(c, a))

proc destroy_tree:
    requires tree(t, a)
    loop 1:
        invariant owns t from a and owns t.children from a and each x in t.children[index(c):]: tree(x, a)

proc sum:
    loop 1:
        invariant t via t
```

The children are all different and each of them is a whole tree. A predicate which uses itself inside `each` about a slice or a
dynamic array doesn't need any other `owns` before it: when there is an element, memory of the array is owned. For a fixed array
`owns` of some pointer must precede, like outside of `each`.

Types of parameters are written like in Odin, for example `[]^Node`, `[dynamic]^Node` or `[4]^Node`.

`each` can also be directly in another `each`:

```
destroy_rows :: proc(rows: [][]^Node, a: Allocator) {
	for row in rows {
		for n in row {
			free(n, a)
		}
		delete(row, a)
	}
	delete(rows, a)
}
```

```
proc destroy_rows:
    requires owns rows from a and each row in rows: (owns row from a and each n in row: owns n from a)
    loop 1:
        invariant owns rows from a
        invariant each r in rows[index(row):]: (owns r from a and each n in r: owns n from a)
    loop 2:
        invariant owns row from a and each m in row[index(n):]: owns m from a
```

A predicate can say the same and it's shorter when it's needed in more places:

```
predicate nodes(row: []^Node, a: Allocator):
    owns row from a and each n in row: owns n from a

proc destroy_rows:
    requires owns rows from a and each row in rows: nodes(row, a)
```

Both notations mean the same, so an array described by one of them can be passed to a procedure which uses the other one. In
the inner `each` every assertion must be about its own element, `each row in rows: each n in row: owns row` is an error.

### Moving elements to an arena

```
Scene :: struct {
	root: ^Tree,
}

set_root :: proc(scene: ^Scene, t: ^Tree, a: Allocator) {
	scene.root = t
}
```

```
proc set_root:
    requires scene in a and tree(t, a)
```

The whole tree is moved to the arena at once and nothing in it can be freed separately anymore. The verifier finds out from the
definition of `tree` that everything reachable from `t` is from `a`. It works in the same way for a list and for an array
whose elements are described by `each`. The definition must therefore talk about all pointers, for a node with a name
`owns n from a` alone isn't enough, `n.name in a` must be there too.

A dynamic array from which something was removed by `pop`, `clear` or `ordered_remove` can't be moved with owned elements,
because its older copy can still contain pointers which are behind the end now.

### Fixed arrays

```
Buffer :: struct {
	bytes: [64]u8,
	used:  int,
}

add :: proc(buffer: ^Buffer, bytes: []u8) {
	for byte in bytes {
		if buffer.used < len(buffer.bytes) {
			buffer.bytes[buffer.used] = byte
			buffer.used += 1
		}
	}
}

use_buffer :: proc(a: Allocator) {
	buffer: Buffer
	add(&buffer, {1, 2})
	add(&buffer, buffer.bytes[:buffer.used])
}
```

```
proc add:

proc use_buffer:
```

An array `[4]T` is a part of the variable, the structure or the block in which it is, and what was written about elements
and parts of slices holds for it too:

- `xs[i]`, `&xs[i]` and `xs[:]` are live as long as that whole is. They can't be freed or passed through `owns … from`, not even
  when the pointer is known to be the same as the one from `new`.
- `p[:]` with `p: ^[4]T` counts as an access to `p`, like the address of a field, so `p` can't be `nil`.
- When a local array is sliced, its address is used, so it's [a variable in memory](#addresses-of-variables): the part
  can't be used after the variable ends.
- The verifier remembers only which pointers were stored to the array, not to which index, unless some contract or invariant
  talks about [ownership of elements](#owned-elements) of such an array. An array declared without a value
  or made by `new` contains `nil`. After `owns` nothing is known about [pointers in elements](#pointers-in-elements).
- Static data, such as string literals, can be stored even in a loop. When a loop stores other pointers, only
  what invariants say is known about elements after it, such as `names via s` or `each x in names: x in a`.
- `for x in xs` doesn't copy the array. Each iteration reads the element from the original memory, so it must stay live and
  changes made by previous iterations are visible.

An array in a parameter can contain only pointers which the caller keeps [live](#live-parameters), or those for which the
contract says something in `each`, such as `each x in xs: x in a` or `each x in xs: owns x from a`.

Elements can be owned like in slices:

```
Table :: struct {
	buckets: [64]^Node,
}

insert :: proc(t: ^Table, n: ^Node, a: Allocator) {
	i := uint(n.value) % len(t.buckets)
	n.next = t.buckets[i]
	t.buckets[i] = n
}

destroy_table :: proc(t: ^Table, a: Allocator) {
	for first in t.buckets {
		n := first
		for n != nil {
			next := n.next
			free(n, a)
			n = next
		}
	}
	free(t, a)
}
```

```
predicate list(n: ^Node, a: Allocator):
    n == nil or (owns n from a and list(n.next, a))

predicate table(t: ^Table, a: Allocator):
    owns t from a and each first in t.buckets: list(first, a)

proc insert:
    borrows table(t, a)
    requires owns n from a

proc destroy_table:
    requires table(t, a)
    loop 1:
        invariant owns t from a and each f in t.buckets[index(first):]: list(f, a)
    loop 2:
        invariant list(n, a)
```

- The array itself isn't owned. It's enough that it can be read, so it can also be in a parameter, a result or a local variable:
  `ensures each n in return: (n == nil or owns n from a)`.
- After `other := nodes` both arrays contain the same pointers and the ownership is there only once. An element can be freed
  through any of them. When an element of one of them is changed, the ownership of the others stays with it and nothing is known
  about elements of the other array.
- The same element must have provably the same index. Two results of `uint(n.value) % 64` are different for the verifier, so the
  index must be stored in a variable as in `insert`.

## Dynamic arrays

```
push :: proc(xs: ^[dynamic]int, x: int, a: Allocator) {
	append(xs, x)
}

numbers :: proc(count: int, a: Allocator) -> [dynamic]int {
	xs := make([dynamic]int, a)
	for i in 0 ..< count {
		push(&xs, i, a)
	}
	return xs
}

total :: proc(a: Allocator) -> int {
	xs := numbers(5, a)
	defer delete(xs)
	append(&xs, 5, 6)
	sum := 0
	for x in xs {
		sum += x
	}
	return sum
}
```

```
proc push:
    borrows owns xs and owns xs^ from a

proc numbers:
    ensures owns return from a
    loop 1:
        invariant owns xs from a

proc total:
    loop 1:
        invariant owns xs from a
```

`owns xs from a` means that `xs` uses the allocator `a` and nobody else owns its whole block. It allows the array to grow and
to be freed by `delete(xs)`. The array can be empty, even without any block.
For `xs: ^[dynamic]int`, `owns xs` is ownership of the variable and `owns xs^` is ownership of the elements, `append` needs both.

`owns xs` without `from` says the same, only the allocator isn't known. The array remembers it itself, so it can grow and be
freed, but it's lost after `free_all` of any arena.

In `borrows` and invariants `owns xs` without `from` also promises that the array has the same allocator at the end as at the
beginning, or `context.allocator` when it had none at the beginning. So `push` from the example doesn't need the parameter `a`,
`borrows owns xs and owns xs^` would be enough and the caller would still know that the array is from `a`. A procedure which
replaces the array by one with another allocator must have separate `requires` and `ensures`, a loop needs an invariant with
`from`. In a predicate `owns xs` without `from` promises nothing about the allocator.

An array which grows can get a new block and free the old one. It depends on its free capacity, which the verifier doesn't
track. So after each `append`, `append_nothing`, `inject_at`, `assign_at`, `reserve`, `resize` and `shrink` nothing which pointed
to the old block can be used: neither `&xs[i]`, nor `xs[i:j]`, nor copies of `xs`.

```
bad_append :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	first, old := &xs[0], xs
	append(&xs, 1)
	first^ = 1 // error
	old[0] = 1 // error
}
```

- `pop`, `pop_front`, `ordered_remove`, `unordered_remove`, `remove_range` and `clear` keep the block, so pointers and copies stay
  live. It's enough for them when the array is live. Except for `pop` and `clear` they move elements: a pointer then refers to
  another element, and when elements contain pointers, [loans](#returning-a-pointer-from-a-live-parameter) from the array end in
  the same way as after `xs[0] = xs[1]`.
- `inject_at` and `assign_at` can't get a part of the same array, such as `inject_at(&xs, 0, ..xs[:])`, because they can free the
  old block before they read it, see [Odin edge cases](odin.md#dynamic-arrays). `append(&xs, ..xs[:])` is fine.
- A literal `[dynamic]T{x, y}` is an array from `context.allocator` which contains `x` and `y`, or an empty one when the
  allocation fails.
- `xs[:]` is only a part, as with slices: it can't be freed and it can't grow, but it can be [lent](#lending-an-element-or-a-part).
- An array which is `in a` can be read, its elements can be replaced and it can be shortened, but it can't grow or use `shrink`. The
  verifier wouldn't find other pointers to the old block, and when `a` isn't an arena, `append` frees that block. An array for a structure
  in an arena must therefore be completed in a variable with `owns xs from a` and then stored to the structure, which turns it to
  `in a`.
- [Pointers in elements](#pointers-in-elements), [`each`](#assertions-about-elements) and [owned elements](#owned-elements) work as
  for slices. Growing keeps what is known about the elements and `append` adds the stored values. When the allocation fails, the
  array stays as it was and an owned `x` from `append(&xs, x)` isn't in it. The verifier doesn't report that nobody frees it then.
- A loop which makes the array grow needs an invariant like `owns xs from a`. `for x in xs` can contain `append`, but it
  goes through the added elements too, see [Odin edge cases](odin.md#changing-the-array-in-a-loop).
- `append(xs, x)` does nothing when `xs == nil`, `pop(&xs)` ends the program when the array is empty, and so
  does `ordered_remove(&xs, i)` when `i` is out of bounds.

### Arrays without an allocator

```
Lines :: struct {
	starts: [dynamic]int,
}

add_line :: proc(lines: ^Lines, start: int) {
	append(&lines.starts, start)
}

two_lines :: proc() -> int {
	lines: Lines
	defer delete(lines.starts)
	add_line(&lines, 0)
	add_line(&lines, 10)
	return len(lines.starts)
}
```

```
proc add_line:
    borrows owns lines and owns lines.starts from context.allocator

proc two_lines:
```

An array declared without a value has no allocator. It takes `context.allocator` when it grows for the first time. So
`owns xs from a` holds for it only when `a` is the same allocator as `context.allocator`. Another allocator needs
`make([dynamic]int, a)`, which allocates nothing and only sets it.

A procedure which gets `owns xs from context.allocator` doesn't know whether the array already has an allocator. When it changes
`context.allocator`, `append` is an error, because it could allocate from the new one. In a predicate `context.allocator` means
the one from the time when the predicate was created.

### `strings.Builder`

```
join_numbers :: proc(xs: []int, a: Allocator) -> string {
	b := strings.builder_make(context.temp_allocator)
	for x, i in xs {
		if i > 0 {
			strings.write_string(&b, ", ")
		}
		strings.write_int(&b, x)
	}
	return strings.clone(strings.to_string(b), a)
}
```

```
proc join_numbers:
    ensures owns return from a
    loop 1:
        invariant owns b.buf
```

`strings.Builder` is a struct with a dynamic array `buf`, so the same rules hold for it. Procedures `strings.write_*` have the
contract `borrows owns b and owns b.buf`. Your procedures which get a builder and write to it need the same one.

- The result of `strings.to_string(b)` is borrowed from `b.buf`: it can't be used after another write,
  `strings.builder_reset` or `strings.builder_destroy`. So `strings.write_string(&b, strings.to_string(b))` is refused too.
- Writes don't change the allocator, so after `b := strings.builder_make(a)` it's `owns b.buf from a` even after writes.
- The text can be returned without a copy by `return strings.to_string(b)` with `ensures return in a`. It moves the builder to
  the arena. `ensures owns return from a` doesn't hold, because the text is only a [part](#slices-and-strings) of the block.
- `strings.builder_make(10, a)` can fail and return a builder without an allocator. So `owns b.buf from a` holds only when the
  error was checked. `strings.builder_make(a)` allocates nothing, so it can't fail.

## Global variables

Any procedure can change a global variable, so the verifier doesn't remember its value. Checks should use a local copy:
`if n := first; n != nil`.

A loop can go through `names` without a copy when nothing in the package assigns to the variable or its fields and nothing
uses its address. All procedures count, even those which aren't proved.

Global variables, and memory reachable from them, can contain only pointers to memory which is never freed: string
literals, other global variables and `nil`. Storing anything else is an error, even memory from an arena which is never
reset. That's why pointers from global variables can always be used and contracts don't mention them.

`&config` can be passed as a [live parameter](#live-parameters), but nobody can own it. Pointers read from global
variables can't be stored to memory which is `in a`, except for strings.

## Loops

A loop is identified by its label or by its order in the procedure, starting from 1. Nested procedures are counted
separately. An invariant holds before each evaluation of the condition. It can use local variables visible there, but not
values of elements from `for x in xs`, only their [indices](#owned-elements).

The condition and the body of a loop can use only memory which the invariants own or
[borrow](#owned-memory-in-a-loop). Everything else owned before the loop is available again after it.

Pointers which are `in a` can be used in the loop without an invariant, unless the invariants own `arena(a)`. If they
do, an iteration can reset the arena, so nothing from it stays live except for what the invariants mention. If they
don't, the loop can only allocate from `a`.

`for x in xs` reads elements in each iteration, so memory of `xs` must be live before each of them. Odin remembers the
length of `xs`, but it reads the pointer again before each iteration. If the loop changed `xs`, it would read the new
slice up to the old length, possibly behind its end. That's why it's an error to assign to the variable `xs` in the
loop. When the slice is read through a pointer as in `for x in p.xs`, or when the address of `xs` is used, each iteration
with calls or assignments through pointers must end with the same slice in `p.xs`. So if `p` is owned, an invariant must
own it too. It can't be proved for memory which is `in a` and for global variables which something in the package
changes, there iterate over a copy: `xs := p.xs`. A part as in `for x in p.xs[1:]` is a copy, `p.xs[:]` and `p.xs[0:]`
aren't and the loop can't contain any calls or assignments through pointers with them. It isn't true for
[dynamic arrays](#dynamic-arrays).
[Odin edge cases](odin.md#changing-the-array-in-a-loop) say what is read when.

In `for i in low ..< high` `low` is evaluated once and `high` before each iteration, after the invariants. So `high` can
use only the same memory as the body. With `..=` it isn't evaluated again after the last iteration.

`for x in next(&it)` calls a procedure before each iteration, see [iterators](#iterators).

[Variables whose address is used](#addresses-of-variables) can be used in a loop without an invariant, unless invariants
own them. Each iteration must keep their ownership. When the loop changes pointers in such a variable, invariants must
say what is known about them, such as `invariant nodes(list.first, a)`. Without it the memory would be lost.

### Live parameters in a loop

```
total_size :: proc(n: ^Node) -> int {
	n := n
	total := 0
	for n != nil {
		total += n.size
		n = n.next
	}
	return total
}
```

```
proc total_size:
    loop 1:
        invariant live n
```

The verifier knows only what invariants say about a variable assigned in the loop. `live n` says that `n` belongs to the
same memory as [live parameters](#live-parameters): it's `nil`, an empty string, immutable static data, or it points to
memory which the caller keeps live during the whole call. Variables which don't change in the loop need no invariant.

`live n` is in fact `n in x`, where `x` is an arena of the caller, which has no name and isn't reset during the call.
Pointers read from this memory are `live` too. Unlike with `in a`, no pointers can be stored there, not even `live`
ones.

`live n` doesn't hold for an owned block or memory which is `in a`, because the procedure can free it with
`free` or `free_all`. Use invariants with `owns`, a predicate, `in` or `via` for them.

### Owned memory in a loop

```
sum_and_destroy :: proc(first: ^Node, a: Allocator) -> int {
	total := 0
	for n := first; n != nil; n = n.next {
		total += n.value
	}
	list_destroy(first, a)
	return total
}
```

```
proc sum_and_destroy:
    requires list(first, a)
    loop 1:
        invariant n via first
```

With the invariant `list(n, a)` the loop would lose the nodes which it has already passed, and `list_destroy` couldn't be
called. `n via first` owns nothing, it only borrows memory reachable from `first` for the loop. After the loop
`list(first, a)` is still owned.

`n` behaves like a [borrowed pointer](#returning-a-pointer-from-a-live-parameter) returned by a procedure: it can be read
and numbers can be stored through it, but not pointers, and it can't be freed. It can be used even after the loop, until
something happens to the borrowed memory. In the loop `first` itself can be used the same way.

- `via` can be followed by a parameter, a result, a local variable, or their field. It can't be read through
  a pointer: for `list: ^List` write `n via list` instead of `n via list.first`. The exception is `old` with values which are
  [live according to the contract](#live-values-behind-an-owned-pointer).
- The loop can't change the variable on the right side of `via`. With `n via n` and `n = n.next` it wouldn't be known where `n`
  pointed at the beginning. Use another variable, or `param(n)` when `n` is also a parameter.
- `first via first` says nothing new about the value of `first`, but it allows the loop to use memory reachable from `first`.
- Everything reachable from `first` must be live before the loop. A predicate must therefore talk about all pointers in
  its memory, as when `first` is passed as a [live parameter](#live-parameters).
- The invariants can't own the same memory at the same time, so `list(first, a) and n via first` is an error. So
  is `arena(a)`, when something reachable from `first` is from `a`.
- With `first in a`, `n` is also `in a` in the loop, so pointers which are `in a` can be stored through it.

A nested loop can borrow only what the body of the outer loop can use. When the outer loop goes through the list with
`n via first`, `m via first` or `m via n` is enough in the inner one. When the outer loop doesn't go
through the list, it needs the invariant `first via first`.

### Iterators

A loop can go through results of a procedure whose last result is a boolean. With `next_char` which returns also `ok`,
`count_chars` from [above](#live-values-behind-an-owned-pointer) can be written like this:

```
next_char :: proc(rest: ^string) -> (res: string, ok: bool) {
	s := rest^
	if len(s) == 0 {
		return
	}
	rest^ = s[1:]
	return s[:1], true
}

count_chars :: proc(s: string) -> int {
	rest := s
	count := 0
	for c in next_char(&rest) {
		if c != " " {
			count += 1
		}
	}
	return count
}
```

```
proc next_char:
    borrows owns rest and live rest^
    ensures res via old(rest^)

proc count_chars:
    loop 1:
        invariant rest via s
```

It's the same as `for` without a condition which starts with `c, ok := next_char(&rest)` and `if !ok { break }`:

- The whole call including its arguments is evaluated before each iteration, after the invariants. So it can use only the
  same memory as the body.
- Variables of the loop are copies of the results, except for the last one. They know only what `ensures` says and
  invariants can't mention them.
- When the call returns `false`, the loop ends and the other results are lost. If one of them was an owned block, nobody can
  free it anymore.

An iteration can take over ownership and free the memory:

```
pop :: proc(list: ^List, a: Allocator) -> (n: ^Node, ok: bool) {
	n = list.first
	if n == nil {
		return nil, false
	}
	list.first = n.next
	return n, true
}

destroy_list :: proc(list: ^List, a: Allocator) {
	for n in pop(list, a) {
		free(n, a)
	}
}
```

```
proc pop:
    borrows owns list and nodes(list.first, a)
    ensures n == nil or owns n from a

proc destroy_list:
    borrows owns list and nodes(list.first, a)
    loop 1:
        invariant owns list and nodes(list.first, a)
```

`for x in f()` where `f` returns a slice and a boolean goes through results of the calls, not through elements of the slice.
It's true even with `#optional_ok`. When the last result is an error and `f` has `#optional_allocator_error`, `f` is called only
once and the loop goes through the elements.

## Grammar

Indentation and line breaks have no meaning and `//` starts a comment. Keywords are recognized by their position, so
variables can be called `from`, `arena` or `old`. Predicates can't be called `arena`, `param`, `return`, `old`, `index` or
`len`.

```
file      = { predicate | proc } .
predicate = "predicate" NAME "(" [ NAME ":" type { "," NAME ":" type } ] ")" ":" assertion .
proc      = [ "trusted" ] "proc" NAME { "." NAME } ":" { contract } { loop } .
contract  = ( "requires" | "ensures" | "borrows" ) assertion .
loop      = "loop" ( NUMBER | LABEL ) ":" "invariant" assertion { "invariant" assertion } .

assertion = conjunct { "or" conjunct } [ "==>" assertion ] .
conjunct  = atom { "and" atom } .
atom      = "owns" operand [ "from" path ]
          | "live" path
          | path "in" path
          | path "via" operand
          | value ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) value
          | [ "!" ] operand
          | "each" NAME "in" path [ "[" [ bound ] ":" [ bound ] "]" ] ":" atom
          | NAME "(" [ argument { "," argument } ] ")"
          | "(" assertion ")" .
argument  = operand | '""' .
value     = argument | bound .
bound     = operand | [ "-" ] NUMBER | "len" "(" operand ")" .
operand   = path | "old" "(" path ")" .
path      = root { "." NAME | "^" } .
root      = NAME | "nil" | ( "param" | "index" ) "(" NAME ")" | "return" [ "(" ( NAME | NUMBER ) ")" ] .
type      = { "^" | "[" [ NUMBER | "dynamic" | [ "$" ] NAME ] "]" } ( "$" NAME | NAME [ "." NAME ] [ "(" type_arg { "," type_arg } ")" ] ) .
type_arg  = type | NUMBER .
```
