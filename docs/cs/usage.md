# Použití

odin-prove ověřuje, že každý přístup programu v Odinu míří do živé paměti a že se nic neuvolní dvakrát ani špatným
alokátorem. Neuvolněná paměť není chyba. Meze polí, `nil`, vlákna a výsledky procedur se nekontrolují.

**Nástroj není hotový:** přečte kontrakty a kód a zkontroluje jména, typy a nepodporované konstrukce. Těla procedur
zatím neověřuje, takže návratový kód nikdy není 0.

```
./build.sh          # sestaví build/odin-prove
./build.sh test     # spustí testy
build/odin-prove <adresář balíčku> [parametry pro odin check]
```

Nástroj spouští `odin` z `PATH`, který musí umět `-export-semantics` (dev-2026-12). Kontrolují se jen soubory, které
`odin check` s danými parametry použije.

Testy potřebují v `PATH` také řešič [Z3](https://github.com/Z3Prover/z3) (vyzkoušená je verze 5.5.0). Samotný nástroj ho
začne používat, až bude ověřovat těla procedur.

Kontrakty a invarianty jsou v souborech s příponou `.proof` v adresáři balíčku, viz [důkazy](proofs.md).

Hlášení jsou dvojího druhu:

- `Error`: kód nebo jeho důkaz je špatně, nebo obsahuje něco, co zatím není podporované.
- `Unproved`: výsledek stojí na kontraktu, který nikdo neověřil. Hlásí se u každé `trusted proc` balíčku a u prvního
  volání každé knihovní procedury.

Návratové kódy jsou 0 (vše je dokázané), 1 (chyby), 2 (bez chyb, ale výsledek stojí na něčem nedokázaném)
a 3 (kontrola nešla spustit).

## Podporovaný kód

- Příkazy: deklarace proměnných, přiřazení, `if`, `for` s podmínkou nebo `for x in slice`, `break`, `continue`, `return`,
  bloky a volání. Deklarovat jde i konstanty, typy a vnořené procedury.
- Výrazy: proměnné, konstanty, literály, pole struktur, `p^`, aritmetika, porovnání a volání. Literál řezu smí být jen
  argumentem volání.
- Alokátor se musí předat výslovně: `new(T, a)`, ne `new(T)`.
- Volaná procedura musí mít kontrakt, třeba prázdný. Z knihoven ho mají `new`, `free`, `free_all`, `strings.clone`
  a `strings.concatenate`. Kontrakty pro jiné balíčky zatím psát nejde.
- Typy se exportují bez jména balíčku. Když mají dva různé typy stejné jméno, použití jejich polí se odmítne.
