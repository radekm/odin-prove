# Použití

odin-prove ověřuje, že každý přístup programu v Odinu míří do živé paměti a že se nic neuvolní dvakrát ani špatným
alokátorem. Neuvolněná paměť není chyba. Meze polí, `nil`, vlákna a výsledky procedur se nekontrolují.

Výsledek platí jen pro běhy, které nesáhnou na paměť přes `nil`. Ověřovač předpokládá, že tam program skončí, ale
překladač může takový přístup vynechat nebo místo něj použít nesmyslnou hodnotu a pokračovat. Přístup, který vede přes
`nil` vždy, je chyba. S parametrem `-check-nil` je chyba i každý přístup, u kterého `nil` nejde vyloučit, a výsledek pak
platí pro všechny běhy. V tom případě se po `new` musí před použitím ukazatele zkontrolovat ukazatel, nebo chyba.

O alokátorech se předpokládá, že `new` vrátí buď ukazatel, nebo chybu. Neplatí to pro prázdný alokátor `Allocator{}`,
který vrátí `nil` bez chyby. U typů s nulovou velikostí se to nepředpokládá.

Výsledek stojí také na překladači, na Z3 a na kontraktech procedur, které nejsou dokázané. Když procedury balíčku volá
jiný balíček, jejich `requires` tam nikdo nekontroluje.

Procedury, které potřebují něco, co zatím nejde ověřit (viz [níže](#co-se-zatím-neověřuje)), nástroj vypíše jako
nedokázané.

## Spuštění

```
./build.sh          # sestaví build/odin-prove
./build.sh test     # spustí testy
build/odin-prove <adresář balíčku> [-check-nil] [parametry pro odin check]
```

Nástroj spouští `odin` z `PATH`, musí to být dev-2026-12a nebo novější. Starší verze předávají větší struktury odkazem,
takže by procedura mohla číst svůj parametr i po uvolnění originálu. Kontrolují se jen soubory, které `odin check`
s danými parametry použije.

V `PATH` musí být také řešič [Z3](https://github.com/Z3Prover/z3) (vyzkoušená je verze 5.5.0).

Samotný ověřovač se testuje náhodnými procedurami, je k tomu potřeba Python a Linux. Procedury, které přijme, se spustí
a žádné spuštění nesmí sáhnout na mrtvou paměť. `BUG` ve výpisu znamená, že ověřovač přijal chybný kód.

```
fuzz/run.sh 1 10               # vyzkouší semínka od 1 do 10, další režimy popisuje `fuzz/fuzz.py`
fuzz/mutate.py                 # postupně rozbije pravidla ověřovače a zkontroluje, že si toho něco všimne
```

## První důkaz

Kontrakty a invarianty jsou v souborech s příponou `.proof` v adresáři balíčku, viz [důkazy](proofs.md). V `list.odin` je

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

a `list.proof` vedle něj říká, že procedura přebírá celý seznam a že `n` je jeho zbytek:

```
predicate list(n: ^Node, a: Allocator):
    n == nil or (owns n from a and list(n.next, a))

proc list_destroy:
    requires list(first, a)
    loop 1:
        invariant list(n, a)
```

`odin-prove` najde čtení uvolněného uzlu:

```
list.odin(15:7) Error: `n.next` isn't proved to be in live memory
	lost at 14:3: `free(n, a)`
	owned here: `list(n.next, a)` (from 13:2)
1 errors, 0 unproved
0 of 1 procedures proved
not proved: list_destroy
```

Když se `n.next` uloží do proměnné ještě před `free`, procedura je dokázaná:

```
0 errors, 0 unproved
1 of 1 procedures proved
```

## Výstup

Hlášení jsou dvojího druhu:

- `Error`: kód nebo jeho důkaz je špatně, nebo obsahuje něco, co zatím není podporované.
- `Unproved`: výsledek stojí na něčem, co nikdo neověřil. Hlásí se u každé `trusted proc` balíčku, u prvního volání každé
  knihovní procedury a u procedur, které ověřovač zatím neumí.

Když chybí vlastnictví, hlášení řekne, kde se ztratilo a co je na tom místě vlastněné. `?` je hodnota, pro kterou program
nemá jméno.

Souhrn na konci říká, kolik procedur balíčku je dokázaných. `trusted proc` se nepočítají. Pak následují seznamy procedur,
na kterých výsledek stojí:

- `not proved`: procedury s chybou nebo s něčím nepodporovaným. Když je v některém kontraktu nebo
  predikátu špatné jméno nebo typ, jsou to všechny.
- `trusted`: všechny `trusted proc` balíčku a volané knihovní procedury.

Návratové kódy jsou 0 (vše je dokázané), 1 (chyby), 2 (bez chyb, ale výsledek stojí na něčem nedokázaném)
a 3 (kontrola nešla spustit).

## Podporovaný kód

- Příkazy: deklarace proměnných, přiřazení, `if`, `for` s podmínkou nebo `for x in slice` (i s `#unroll`), `break`,
  `continue`, `return`, bloky a volání. Deklarovat jde i konstanty, typy a vnořené procedury.
- Výrazy: proměnné, konstanty, literály, pole struktur, `p^`, aritmetika, porovnání a volání. Literál řezu smí být jen
  argumentem volání.
- Alokátor se musí předat výslovně: `new(T, a)`, ne `new(T)`.
- Volaná procedura musí mít kontrakt, třeba prázdný. Z knihoven ho mají `new`, `free`, `free_all`, `strings.clone`
  a `strings.concatenate`. Kontrakty pro jiné balíčky zatím psát nejde.
- Typy se exportují bez jména balíčku. Když mají dva různé typy stejné jméno, použití jejich polí se odmítne.

## Co se zatím neověřuje

- Parametry jiných typů než ukazatel, řetězec, řez, číslo, `bool`, výčet, alokátor a struktura. Paměť, která obsahuje
  jiné typy, například mapy nebo `any`, nejde předat jako [živý parametr](proofs.md#živé-parametry) a uložit je do
  paměti, která je `in a`, také nejde.
- Vrácení ukazatele do paměti, kterou má procedura jen půjčenou přes `borrows list(first, a)`. `live` v `ensures`
  funguje jen pro živé parametry.
- Uvolnění uzlu, který našla jiná procedura, jeho vyjmutí ze seznamu nebo uložení ukazatelů do něj, když je seznam
  vlastněný.
- Invariant, který vlastní seznam a zároveň má ukazatel do něj, například `list(first, a) and live n from first`. Cyklus
  proto nemůže seznam procházet a zároveň do něj ukládat ukazatele nebo z něj uzly vyjímat.
- Vypůjčení z literálu řezu, například `find_name({"a", "b"})` s `ensures live return`.
- Předání vlastněného řezu, jehož prvky obsahují ukazatele, jako živého parametru a jeho převod na `in a`.
- Alokátor, který není parametrem procedury a jehož `arena` procedura nevlastní.
- Kontrakty, které mohou platit až po rozbalení více než 16 predikátů, viz
  [rozporné předpoklady](proofs.md#rozporné-předpoklady).
- Procedury s více než 10 000 cestami. Každé `if`, o kterém nejde rozhodnout, může jejich počet zdvojnásobit. Když je
  v proceduře chyba, hledají se další chyby jen na prvních 50 cestách.
