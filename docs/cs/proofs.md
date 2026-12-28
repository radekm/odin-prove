# Důkazy

Všechny soubory `.proof` v adresáři patří k balíčku, který v něm je.

```
predicate list(n: ^Node, a: Allocator):
    n == nil or (owns n from a and list(n.next, a))

proc list_destroy:
    requires list(first, a)
    loop 1:
        invariant list(n, a)
```

## Tvrzení

- `owns p from a`: `p` není `nil`, vznikl v `a` a nikdo jiný ho nevlastní. Jde uvolnit pomocí `free(p, a)`.
- `p in a`: `p` jde používat, dokud se `a` neresetuje. Je to `nil`, prázdný řetězec, neměnná statická data, například
  řetězcový literál, nebo ukazuje do paměti získané z `a` od jejího posledního resetu. Nikdy nedovoluje `free`. Ukazatele
  přečtené z takové paměti jsou také `in a` a uložit do ní jde jen ukazatele, které jsou `in a`.
- `arena(a)`: nikdo jiný `a` nepoužívá, takže je dovolené `free_all(a)`.
- `A and B`: platí obojí a žádnou paměť nevlastní obě části zároveň, viz [níže](#and).
- `A or B`: když neplatí `A`, platí `B`. `A` smí být jen porovnání, viz [níže](#or).
- `==`, `!=`: ukazatel nebo řez s `nil`, dva ukazatele stejného typu, nebo řetězec s `""`.
- `name(...)`: predikát deklarovaný ve stejném balíčku. Když používá sám sebe nebo později deklarovaný predikát, musí
  tomu použití předcházet `owns`. Alokátory v predikátu musí být jeho parametry.

Tvrzení smí číst jen paměť, kterou samo vlastní díky předchozímu `owns`. `owns n from a and list(n.next, a)` je tedy
v pořádku, ale v `list(n.next, a) and owns n from a` se `n.next` přečíst nedá.

### `and`

Paměť má jen jednoho vlastníka, takže `owns p from a and owns q from a` znamená i to, že `p` a `q` jsou různé bloky. Jinak
by `free(p, a)` a po něm `free(q, a)` mohlo uvolnit tentýž blok dvakrát. Ze stejného důvodu
`owns n from a and list(n.next, a)` znamená, že `n` není ve zbytku seznamu.

Týká se to jen `owns`, `arena` a predikátů, které je obsahují. `in` a porovnání nic nevlastní:

- `p in a and q in a`: `p` a `q` se smí rovnat.
- `owns p from a and p != nil`: obě části mluví o `p`, vlastní ho jen první.
- `owns p from a and owns p from a`: neplatí nikdy.
- `arena(a) and arena(b)`: `a` a `b` jsou různé arény.

Několik `requires` jedné procedury znamená totéž jako jedno s `and`. Stejně je to s několika `ensures` a s několika
invarianty jednoho cyklu.

### `or`

Když `A` platí, `A or B` o `B` nic neříká. `n == nil or owns n from a` tedy znamená, že buď je `n` `nil` a nevlastní se
nic, nebo `n` není `nil` a vlastní se.

Ověřovač pokračuje pro každou možnost zvlášť, takže je musí umět rozlišit. Porovnání se rozhodnout dá, vlastnictví ne:
za běhu nic neříká, která část `owns p from a or owns q from a` platí, takže by nešlo uvolnit ani jeden z ukazatelů. Proto
vlevo nesmí být `owns`, `in`, `arena`, predikát ani `and`.

Možností může být víc, všechny kromě poslední musí být porovnání: `p == nil or p == q or owns p from a`.

## Procedury

- `requires` musí platit při volání procedury, `ensures` při návratu a `borrows` v obou případech.
- `return` je jediný výsledek, pojmenované výsledky mají svá jména. Výsledky jde použít v `ensures` a v invariantech.
- Parametr s ukazatelem, který není v `owns`, `in` ani v predikátu, musí být živý po celé volání, včetně všeho, co je
  z něj dosažitelné.
- Vnořené procedury se píšou jako `outer.inner`.
- Tělo `trusted proc` se neověřuje a procedura se vypíše jako nedokázaná.
- `main` a procedury s `@(init)`, `@(fini)` nebo `@(test)` nesmí mít `requires` ani `borrows`.

## Cykly

Cyklus se označí labelem, nebo pořadím v proceduře od 1. Vnořené procedury se počítají zvlášť. Invariant platí před
každým vyhodnocením podmínky. Smí používat lokální proměnné, které jsou tam vidět, ale ne proměnnou z `for x in xs`.

Podmínka a tělo cyklu smí používat jen paměť, kterou vlastní invarianty. Ostatní vlastnictví se vrátí až za cyklem.

## Gramatika

Odsazení a konce řádků nemají význam, `//` začíná komentář. Klíčová slova se poznají podle pozice, takže proměnná se smí
jmenovat `from` nebo `arena`.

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
