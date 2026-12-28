# Použití

odin-prove ověřuje, že každý přístup programu v Odinu míří do živé paměti a že se nic neuvolní dvakrát ani špatným
alokátorem. Neuvolněná paměť není chyba. Meze polí, `nil`, vlákna a výsledky procedur se nekontrolují.

Výsledek platí jen pro běhy, které nesáhnou na paměť přes `nil`. Ověřovač předpokládá, že tam program skončí, ale
překladač může takový přístup vynechat nebo místo něj použít nesmyslnou hodnotu a pokračovat. Přístup, který vede přes
`nil` vždy, je chyba. S parametrem `-check-nil` je chyba i každý přístup, u kterého `nil` nejde vyloučit, a výsledek pak
platí pro všechny běhy. V tom případě se po `new` musí před použitím ukazatele zkontrolovat ukazatel, nebo chyba.

O alokátorech se předpokládá, že `new` vrátí buď ukazatel, nebo chybu. Neplatí to pro prázdný alokátor `Allocator{}`,
který vrátí `nil` bez chyby. U typů s nulovou velikostí se to nepředpokládá.

**Nástroj není hotový:** procedury, které potřebují něco, co zatím neumí ověřit (viz [níže](#co-se-zatím-neověřuje)),
vypíše jako nedokázané.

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

Kontrakty a invarianty jsou v souborech s příponou `.proof` v adresáři balíčku, viz [důkazy](proofs.md).

Hlášení jsou dvojího druhu:

- `Error`: kód nebo jeho důkaz je špatně, nebo obsahuje něco, co zatím není podporované.
- `Unproved`: výsledek stojí na něčem, co nikdo neověřil. Hlásí se u každé `trusted proc` balíčku, u prvního volání každé
  knihovní procedury a u procedur, které ověřovač zatím neumí.

Když chybí vlastnictví, hlášení řekne, kde se ztratilo a co je na tom místě vlastněné. `?` je hodnota, pro kterou program
nemá jméno:

```
list.odin(25:7) Error: `n.next` isn't proved to be in live memory
	lost at 24:3: `free(n, a)`
	owned here: `list(n.next, a)` (from 23:2)
```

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
- Cykly, které procházejí živý parametr, například `for n != nil { n = n.next }`. Invariant neumí říct, že `n` je pořád
  živý, takže se přístupy přes něj hlásí jako chyby. Rekurze funguje.
- Předání vlastněného řezu, jehož prvky obsahují ukazatele, jako živého parametru a jeho převod na `in a`.
- Alokátor, který není parametrem procedury a jehož `arena` procedura nevlastní.
- Procedury s více než 10 000 cestami. Každé `if`, o kterém nejde rozhodnout, může jejich počet zdvojnásobit. Když je
  v proceduře chyba, hledají se další chyby jen na prvních 50 cestách.
