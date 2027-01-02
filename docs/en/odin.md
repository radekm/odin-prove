# Odin edge cases

Behavior of Odin which can be surprising and which affects what the verifier accepts. Everything was checked by running it with
dev-2026-12a, both without optimizations and with `-o:speed`. Some of it can be just a property of the compiler which may change.

## Changing the array in a loop

| `for x in …` | The length is read | The pointer to elements is read |
|---|---|---|
| slice `xs`, `xs[:]` or `xs[0:]` | once at the beginning | before each iteration |
| dynamic array `xs` | before each iteration | before each iteration |
| part `xs[1:]`, `xs[:n]`, for a dynamic array also `xs[:]` | once at the beginning | once at the beginning |
| fixed array `xs` | it's given by the type | the array isn't copied, elements are read from the original memory |

- **A slice** can't change in the loop. The program would read the new slice up to the old length, possibly behind its end, and
  no bounds check would notice it. The verifier refuses it:

```
xs := []int{1, 2, 3}
for x in xs {
	xs = other // when `other` is shorter, this reads behind its end
}
```

- **A dynamic array** can grow in the loop, but the loop goes through the added elements too. So this one ends only when there is
  no memory left. The verifier doesn't warn about it, because it doesn't check that loops end:

```
for x in xs {
	append(&xs, x) // `for x in xs[:]` goes only through the original elements
}
```

- Another **dynamic array**, even a shorter one, can be assigned in the loop, or it can be shortened by `pop` and `clear`. The
  loop always knows the current length, so it doesn't read behind the end, it only ends sooner. But it continues with the next
  index, it doesn't start again:

```
xs := make([dynamic]int)
append(&xs, 1, 2, 3)
ys := make([dynamic]int)
append(&ys, 10, 20)
for x, i in xs { // goes through 1 and 20
	if i == 0 {
		xs = ys
	}
}
```

- In `for &x in xs`, `x` points directly to the array. After `append(&xs, …)` it can point to a freed block, so the verifier
  doesn't allow using it until the end of the iteration. After `xs = ys` it's still valid, but it points to the original array,
  not to the new one.
- In `for x in xs`, `x` is a copy. Changes of later elements of a fixed array are visible, even though `xs` looks like a value.
- In `for x in p.xs`, `p` is read only once. When `p` changes in the loop, the loop still goes through the original `p.xs`.

What it means for proofs is described in [Loops](proofs.md#loops) and [Dynamic arrays](proofs.md#dynamic-arrays).

## Other loops

- In `for i in low ..< high`, `low` is evaluated once and `high` before each iteration. With `..=` it isn't evaluated again after
  the last iteration.
- `for x in f()` where `f` returns a slice and a boolean doesn't go through elements of the slice. It calls `f` before each
  iteration until it returns `false`, and `x` is the whole slice.

## Dynamic arrays

- An array declared without a value has no allocator. It takes the `context.allocator` from the time when it first grows, not
  from its declaration. `xs = nil` removes the allocator again.
- `clear(&xs)` keeps the block and the capacity, so `xs == nil` is false then. `make([dynamic]int, a)`, on the other hand,
  allocates nothing and is `nil`.
- A copy `ys := xs` uses the same block. When one of them grows, the other one can refer to freed memory. When there is space in
  the block, `append` to both copies stores the elements to the same place and the second one overwrites the first one. The
  verifier always refuses using the old copy after `append`.
- `append(&xs, x)` can free the old block, so pointers to it and copies of `xs` can't be used then. `xs = ys` frees nothing:
  pointers to the old block stay valid and the program must free it itself through another copy. `xs` and `ys` then share one
  block.
- When `make([dynamic]T, 10, a)` fails, it returns an empty array with the allocator `a`. But `strings.builder_make(10, a)`
  returns a builder without an allocator, so later writes to it succeed, they only use `context.allocator`.
- `append(p, x)` does nothing when `p == nil` and the program continues.
- `pop` and `pop_front` of an empty array are checked only by `assert`, so with `-disable-assert` they read outside of the
  array. `pop_safe` and `pop_front_safe` return `false`.
- `append(&xs, ..xs[:])` works, `append` notices that it copies a part of the same array. But `assign_at(&xs, 1, ..xs[:])` and
  `inject_at(&text, 0, string(text[:]))` first free the old block and then read it. `inject_at(&xs, i, ..xs[:])` notices a part
  of the same array, except when `i` is past the end and the part is beyond the length of an array which was shortened. See
  [#9029](https://github.com/odin-lang/Odin/issues/9029).
- `inject_at(&xs, i, x)` with `i` past the end makes the array longer and fills the gap with zeros. The program ends when `i` is
  negative. `assign_at` makes the array longer too, but for a negative `i` it only returns `false`.
- `ordered_remove(&xs, i)` moves the following elements, so `&xs[i]` then points to another element. In `for x, i in xs` it
  skips the element after the removed one:

```
for x, i in xs { // 2, 4 remain from 1, 2, 3, 4
	ordered_remove(&xs, i)
}
```

- `append(&xs, x, y)` can store only some of the elements when the allocation fails but there is still some space. The first result
  says how many.
- `shrink(&xs)` usually moves the block and for an empty array it frees it, `xs == nil` is true then. `shrink(&xs, 2)` also cuts
  a longer array. In an arena which can't free a single block, `shrink` of an empty array returns an error and changes nothing.
- `non_zero_resize` leaves in the new elements whatever was in the memory, including previous elements of the same array.
- A literal `[dynamic]int{1, 2}` allocates from `context.allocator` before its elements are evaluated. When the allocation fails,
  the array is empty and nothing else tells the program. `[dynamic]int{}` is a zero value, so it has no allocator.

## Slices and strings

- An empty part doesn't have to be `nil`: `xs[:0]` points to the start of the block and `delete(xs[:0], a)` would free all of it.
- `make([]int, 0, a)`, `strings.clone("", a)` and the literal `""` are `nil`, though.
- `string(bytes)` isn't a copy. When `bytes` change, the string changes too.
- When the index calls a procedure which changes the slice, `xs[f(&xs)]` uses the old pointer but the new length, so it can read
  behind the end. `xs[f(&xs):]` uses the new slice.

## `#no_bounds_check`

- It applies to everything in the procedure, in the block or in the statement, but not to called or nested procedures.
- A deferred statement is checked according to the place where it's executed, not where it's written. In a
  block with the directive it isn't checked at the end of the block. Neither is it checked here:

```
set :: proc(xs: []int, i: int) {
	defer xs[i] = 1 // `return` executes it
	#no_bounds_check return
}
```

  The same holds for `break`, `continue` and `or_return`. `#no_bounds_check defer xs[i] = 1` is therefore always checked, unless the
  directive is also around it.
- `#no_bounds_check when` applies to statements of the chosen branch. A `defer` in the branch belongs to the block around `when`,
  so the directive doesn't apply to it.
- It also turns off the check of `#unroll(n, tail=.None)` that the number of iterations is a multiple of `n`. The program then
  silently skips the last iterations.

## `@(disabled=...)`

- The compiler removes calls of a procedure with `@(disabled=true)` including their arguments: `log(f())` doesn't call `f`. It
  applies in `defer` too.
- Calls through a variable aren't removed. After `p := log`, `p(f())` calls both `f` and the body of `log`.
- A procedure group skips disabled procedures. So for `show :: proc{show_int, show_any}` with `show_int` disabled, `show(1)` calls
  generic `show_any`. When no other procedure matches, the program can't be compiled.
- The compiler checks the body of a disabled procedure, but only the header of a generic one.
- `false` and `ODIN_DISABLE_ASSERT` aren't keywords, a package can declare its own constant `false :: true`.

## `#no_alias`

`#no_alias` on a parameter promises that nothing else leads to its memory during the call. The compiler turns it into `noalias` for
LLVM and reports no violations. The overview of the language on odin-lang.org doesn't mention it, the following was tried and can
change:

```
set :: proc(#no_alias a: ^int, b: ^int) -> int {
	a^ = 1
	b^ = 2
	return a^ // for `set(&x, &x)` it's 1 with `-o:size` and `-o:speed`, otherwise 2
}
```

- `#no_alias` on one of both parameters is enough. In `#no_alias a, b: ^int` it applies to both.
- For a slice, a string and a dynamic array passed by value it's about the elements. For `^T` it's only about `T` itself, so in
  `#no_alias xs: ^[dynamic]int` it's only about the header of the array. It doesn't say where pointers inside lead.
- A pointer read from that memory is another way: when `n.next == n`, nothing can be stored to `n` through `n.next`. A pointer which
  the procedure derives from the parameter, or stores somewhere by itself, is fine.
- Another procedure called during the call can break the promise too, even when it has no `#no_alias`.
- It isn't a part of the type of the procedure. `set` can be stored to a variable of type `proc(a: ^int, b: ^int) -> int` and the
  promise holds even when it's called through the variable.

What it means for proofs is described in [Parameters with `#no_alias`](proofs.md#parameters-with-no_alias).

## Generic structures

- `^D`, where `D :: distinct List(int)`, can be passed to parameters `^List($T)` and `^$L/List($T)`. Inside of the procedure the
  parameter has the type `^D`, not `^List(int)`, so `when type_of(list) == ^D` can choose another branch, although `T` is `int` in
  both cases.
- `nil` can't be passed to a procedure with the parameter `^List($T)`, its type can't be found from anything.

## Order of evaluation

- An assignment first evaluates addresses on the left, then values on the right, and stores them at the end. So
  `xs[0] = append(&xs, 1)` can write to the old block, which is already freed.
- Named arguments are evaluated in the order in which they are written, not in the order of parameters.
- With `xs: ..int` arguments of the call `f(1, 2)` are on the stack of the caller. Another such call in the same procedure can
  overwrite them. `f()` passes `nil`.
- `p = {p.b, p.a}` swaps the values, the whole literal is evaluated before it's stored.
- `len(f())` doesn't call `f` when it returns a fixed array, the length is known from the type.
- `case` values are evaluated one by one until one matches. `case:` is used last, even when it's written first.

## `defer`, `context` and literals

- `defer` can't change the returned value, but it can see it in a named result.
- A change of `context.allocator` lasts only until the end of the block. `defer` uses `context` from the place where it's written.
  It isn't always true because of compiler bugs, see [#8218](https://github.com/odin-lang/Odin/issues/8218) and
  [#9021](https://github.com/odin-lang/Odin/issues/9021).
- `&Node{...}` is on the stack. In a loop it has the same address in each iteration, so the address can't be kept.
- An access through `nil` doesn't have to end the program. With `-o:speed` it can continue with a garbage value.
