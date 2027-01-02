# Zvláštnosti jazyka Odin

Chování Odinu, které může překvapit a které má vliv na to, co ověřovač přijme. Všechno je ověřené spuštěním ve verzi
dev-2026-12a, bez optimalizací i s `-o:speed`. Některé z toho může být jen vlastnost překladače, která se může změnit.

## Změna procházeného pole

| `for x in …` | Délka se čte | Ukazatel na prvky se čte |
|---|---|---|
| řez `xs`, `xs[:]` nebo `xs[0:]` | jednou na začátku | před každou iterací |
| dynamické pole `xs` | před každou iterací | před každou iterací |
| část `xs[1:]`, `xs[:n]`, u dynamického pole i `xs[:]` | jednou na začátku | jednou na začátku |
| pole pevné délky `xs` | je daná typem | pole se nekopíruje, prvky se čtou z původní paměti |

- **Řez** se v cyklu nesmí změnit. Program by četl nový řez až do staré délky, třeba i za jeho koncem, a kontrola mezí to
  nezachytí. Ověřovač to odmítne:

```
xs := []int{1, 2, 3}
for x in xs {
	xs = other // když je `other` kratší, čte se za jeho koncem
}
```

- **Dynamické pole** se v cyklu zvětšit smí, ale cyklus projde i přidané prvky. Tento proto skončí, až když dojde paměť.
  Ověřovač na to neupozorní, protože konec cyklů nekontroluje:

```
for x in xs {
	append(&xs, x) // `for x in xs[:]` projde jen původní prvky
}
```

- Do **dynamického pole** jde v cyklu i přiřadit jiné, třeba kratší, nebo ho zkrátit pomocí `pop` a `clear`. Cyklus zná vždy
  aktuální délku, takže za konec nesáhne, jen dřív skončí. Pokračuje ale dalším indexem, nezačíná znovu:

```
xs := make([dynamic]int)
append(&xs, 1, 2, 3)
ys := make([dynamic]int)
append(&ys, 10, 20)
for x, i in xs { // projde 1 a 20
	if i == 0 {
		xs = ys
	}
}
```

- V `for &x in xs` ukazuje `x` přímo do pole. Po `append(&xs, …)` může ukazovat do uvolněného bloku, takže ho ověřovač až do
  konce iterace nedovolí použít. Po `xs = ys` platí dál, ale ukazuje do původního pole, ne do nového.
- V `for x in xs` je `x` kopie. U pole pevné délky jsou změny dalších prvků vidět, i když samotné `xs` vypadá jako hodnota.
- V `for x in p.xs` se `p` přečte jen jednou. Když se `p` v cyklu změní, prochází se dál původní `p.xs`.

Co z toho plyne pro důkazy, je v částech [Cykly](proofs.md#cykly) a [Dynamická pole](proofs.md#dynamická-pole).

## Ostatní cykly

- V `for i in low ..< high` se `low` vyhodnotí jednou, `high` před každou iterací. U `..=` se po poslední iteraci už
  nevyhodnotí.
- `for x in f()`, kde `f` vrací řez a `bool`, neprochází prvky řezu. Volá `f` před každou iterací, dokud nevrátí `false`, a `x`
  je celý řez.

## Dynamická pole

- Pole deklarované bez hodnoty nemá alokátor. Vezme si `context.allocator`, který platí při prvním zvětšení, ne při deklaraci.
  `xs = nil` alokátor zase smaže.
- `clear(&xs)` nechá blok i kapacitu, takže `xs == nil` pak neplatí. `make([dynamic]int, a)` naopak nic nealokuje a `nil` je.
- Kopie `ys := xs` používá stejný blok. Když se jedna z nich zvětší, druhá může ukazovat na uvolněnou paměť. Když je v bloku
  místo, uloží `append` do obou kopií prvek na stejné místo a druhý přepíše první. Ověřovač použití staré kopie
  po `append` odmítne vždy.
- `append(&xs, x)` může starý blok uvolnit, takže ukazatele do něj a kopie `xs` pak nejde použít. `xs = ys` neuvolní nic: ukazatele
  do starého bloku platí dál a uvolnit ho musí program sám přes jinou kopii. `xs` a `ys` potom sdílejí jeden blok.
- Když `make([dynamic]T, 10, a)` selže, vrátí prázdné pole s alokátorem `a`. `strings.builder_make(10, a)` ale vrátí
  builder bez alokátoru, takže se do něj dál zapisuje bez chyby, jen z `context.allocator`.
- `append(p, x)` pro `p == nil` neudělá nic a program pokračuje.
- `pop` a `pop_front` na prázdném poli hlídá jen `assert`, takže s `-disable-assert` čtou mimo pole. `pop_safe`
  a `pop_front_safe` vrátí `false`.
- `append(&xs, ..xs[:])` funguje, `append` pozná, že kopíruje část téhož pole. `assign_at(&xs, 1, ..xs[:])`
  a `inject_at(&text, 0, string(text[:]))` ale nejdřív uvolní starý blok a pak z něj čtou. `inject_at(&xs, i, ..xs[:])` část
  téhož pole pozná, kromě `i` za koncem a části, která po zkrácení pole leží za jeho délkou. Viz
  [#9029](https://github.com/odin-lang/Odin/issues/9029).
- `inject_at(&xs, i, x)` s `i` za koncem pole zvětší a mezeru vyplní nulami. Pro záporné `i` program skončí. `assign_at` pole
  také zvětší, ale pro záporné `i` jen vrátí `false`.
- `ordered_remove(&xs, i)` posune další prvky, takže `&xs[i]` pak ukazuje na jiný prvek. V `for x, i in xs` se tím prvek po
  odebraném přeskočí:

```
for x, i in xs { // z 1, 2, 3, 4 zůstane 2, 4
	ordered_remove(&xs, i)
}
```

- `append(&xs, x, y)` může při nepovedené alokaci uložit jen některé prvky, když na ně ještě zbývá místo. Kolik jich je, říká
  první výsledek.
- `shrink(&xs)` obvykle blok přesune a u prázdného pole ho uvolní, `xs == nil` pak platí. `shrink(&xs, 2)` zkrátí i delší
  pole. V aréně, která neumí uvolnit jeden blok, vrátí `shrink` prázdného pole chybu a nic se nezmění.
- `non_zero_resize` nechá v nových prvcích, co v paměti zbylo, i po předchozích prvcích téhož pole.
- Literál `[dynamic]int{1, 2}` alokuje z `context.allocator`, a to dřív, než se vyhodnotí jeho prvky. Když alokace selže,
  je pole prázdné a program se to jinak nedozví. `[dynamic]int{}` je nulová hodnota, tedy bez alokátoru.

## Řezy a řetězce

- Prázdná část nemusí být `nil`: `xs[:0]` ukazuje na začátek bloku a `delete(xs[:0], a)` by ho celý uvolnil.
- `make([]int, 0, a)`, `strings.clone("", a)` i literál `""` ale `nil` jsou.
- `string(bytes)` není kopie. Když se `bytes` změní, změní se i řetězec.
- Když index volá proceduru, která řez změní, `xs[f(&xs)]` použije starý ukazatel, ale novou délku, takže může číst za koncem.
  `xs[f(&xs):]` použije nový řez.

## `#no_bounds_check`

- Platí pro všechno v proceduře, bloku nebo příkazu, ale ne pro volané a vnořené procedury.
- Odložený příkaz se kontroluje podle místa, kde se provede, ne kde je zapsaný. V bloku s direktivou se
  na jeho konci nekontroluje. Nekontroluje se ale ani tady:

```
set :: proc(xs: []int, i: int) {
	defer xs[i] = 1 // provede ho `return`
	#no_bounds_check return
}
```

  Totéž platí pro `break`, `continue` a `or_return`. `#no_bounds_check defer xs[i] = 1` se proto kontroluje vždy, pokud není
  direktiva i kolem něj.
- `#no_bounds_check when` platí pro příkazy zvolené větve. `defer` ve větvi patří k bloku kolem `when`, takže pro něj
  neplatí.
- Vypne i kontrolu `#unroll(n, tail=.None)`, že počet iterací je násobek `n`. Program pak poslední iterace tiše vynechá.

## `@(disabled=...)`

- Volání procedury s `@(disabled=true)` překladač vynechá i s argumenty: v `log(f())` se `f` nezavolá. Platí to i v `defer`.
- Volání přes proměnnou nevynechá. Po `p := log` zavolá `p(f())` proceduru `f` i tělo `log`.
- Skupina procedur vypnutou proceduru přeskočí. Pro `show :: proc{show_int, show_any}` s vypnutou `show_int` tak `show(1)`
  zavolá generickou `show_any`. Když žádná jiná nevyhovuje, program nejde přeložit.
- Tělo vypnuté procedury překladač zkontroluje, u generické jen hlavičku.
- `false` ani `ODIN_DISABLE_ASSERT` nejsou klíčová slova, balíček si může deklarovat vlastní konstantu `false :: true`.

## `#no_alias`

`#no_alias` u parametru slibuje, že se k jeho paměti během volání nedá dostat jinudy. Překladač z něj dělá `noalias` pro LLVM a žádné
porušení nehlásí. Přehled jazyka na odin-lang.org ho nezmiňuje, následující je vyzkoušené a může se změnit:

```
set :: proc(#no_alias a: ^int, b: ^int) -> int {
	a^ = 1
	b^ = 2
	return a^ // pro `set(&x, &x)` je to 1 s `-o:size` a `-o:speed`, jinak 2
}
```

- Stačí `#no_alias` u jednoho z obou parametrů. V `#no_alias a, b: ^int` platí pro oba.
- U řezu, řetězce a dynamického pole předaného hodnotou mluví o prvcích. U `^T` jen o samotném `T`, takže v
  `#no_alias xs: ^[dynamic]int` jen o hlavičce pole. Kam vedou ukazatele uvnitř, neříká.
- Ukazatel přečtený z té paměti je jiná cesta: když `n.next == n`, nesmí se přes `n.next` zapisovat do `n`. Ukazatel, který procedura
  odvodí z parametru nebo ho sama někam uloží, je v pořádku.
- Slib poruší i další procedura, kterou volaná zavolá, a to i když sama `#no_alias` nemá.
- Není součástí typu procedury. `set` jde uložit do proměnné typu `proc(a: ^int, b: ^int) -> int` a slib platí i při volání přes ni.

Co to znamená pro důkazy, je v části [Parametry s `#no_alias`](proofs.md#parametry-s-no_alias).

## Generické struktury

- `^D`, kde `D :: distinct List(int)`, jde předat parametru `^List($T)` i `^$L/List($T)`. Uvnitř procedury má parametr typ `^D`, ne
  `^List(int)`, takže `when type_of(list) == ^D` může zvolit jinou větev, i když je `T` v obou případech `int`.
- Proceduře s parametrem `^List($T)` nejde předat `nil`, typ není z čeho odvodit.

## Pořadí vyhodnocení

- V přiřazení se nejdřív vyhodnotí adresy vlevo, potom hodnoty vpravo a nakonec se ukládá. `xs[0] = append(&xs, 1)` proto může
  zapsat do starého, už uvolněného bloku.
- Pojmenované argumenty se vyhodnocují v pořadí, v jakém jsou zapsané, ne v pořadí parametrů.
- U `xs: ..int` leží argumenty volání `f(1, 2)` na zásobníku volajícího. Další takové volání ve stejné proceduře je může přepsat.
  `f()` předá `nil`.
- `p = {p.b, p.a}` hodnoty prohodí, literál se celý vyhodnotí před uložením.
- `len(f())` u pole pevné délky `f` nezavolá, délka je známá z typu.
- `case` se vyhodnocují postupně do první shody. `case:` se použije až nakonec, i když je zapsané jako první.

## `defer`, `context` a literály

- `defer` nezmění vrácenou hodnotu, ale vidí ji v pojmenovaném výsledku.
- Změna `context.allocator` platí jen do konce bloku. `defer` používá `context` z místa, kde je zapsaný. Kvůli chybám překladače to
  neplatí vždy, viz [#8218](https://github.com/odin-lang/Odin/issues/8218) a
  [#9021](https://github.com/odin-lang/Odin/issues/9021).
- `&Node{...}` leží na zásobníku. V cyklu má v každé iteraci stejnou adresu, takže si ji nejde schovat.
- Přístup přes `nil` program nemusí ukončit. S `-o:speed` může pokračovat s nesmyslnou hodnotou.
