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
- `A and B`: platí obojí a vlastní různou paměť.
- `A or B`: když neplatí `A`, platí `B`. `A` smí být jen porovnání.
- `==`, `!=`: ukazatel nebo řez s `nil`, dva ukazatele stejného typu, nebo řetězec s `""`.
- `name(...)`: predikát deklarovaný ve stejném balíčku. Když používá sám sebe nebo později deklarovaný predikát, musí
  tomu použití předcházet `owns`. Alokátory v predikátu musí být jeho parametry.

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
