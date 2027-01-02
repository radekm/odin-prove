# Použití

odin-prove ověřuje, že každý přístup programu v Odinu míří do živé paměti a že se nic neuvolní dvakrát ani špatným
alokátorem. Neuvolněná paměť není chyba. `nil`, vlákna a výsledky procedur se nekontrolují. Meze řezů kontroluje program za
běhu, proto nejde použít `-no-bounds-check`. Kde kontrolu vypne `#no_bounds_check`, [musí být meze
dokázané](proofs.md#meze-bez-kontroly). Podmínkám `assert` ověřovač věří a `assert` hlídá i `pop` a `pop_front` na prázdném
dynamickém poli, takže program, který je volá, se nesmí přeložit s `-disable-assert`.

Výsledek platí jen pro běhy, které nesáhnou na paměť přes `nil`. Ověřovač předpokládá, že tam program skončí, ale
překladač může takový přístup vynechat nebo místo něj použít nesmyslnou hodnotu a pokračovat. Přístup, který vede přes
`nil` vždy, je chyba. S parametrem `-check-nil` je chyba i každý přístup, u kterého `nil` nejde vyloučit, a výsledek pak
platí pro všechny běhy. V tom případě se po `new` musí před použitím ukazatele zkontrolovat ukazatel, nebo chyba.

O alokátorech se předpokládá, že `new` a `make` vrátí buď paměť, nebo chybu. Neplatí to pro prázdný alokátor `Allocator{}`,
který vrátí `nil` bez chyby. U typů s nulovou velikostí se to nepředpokládá.

Výsledek stojí také na překladači, na Z3 a na kontraktech procedur, které nejsou dokázané. Když procedury balíčku volá
jiný balíček, jejich `requires` tam nikdo nekontroluje. Nikdo nekontroluje ani to, co jiné balíčky uloží do globálních
proměnných balíčku.

Procedury, které potřebují něco, co zatím nejde ověřit (viz [níže](#co-se-zatím-neověřuje)), nástroj vypíše jako
nedokázané.

## Spuštění

```
./build.sh          # sestaví build/odin-prove
./build.sh test     # spustí testy
build/odin-prove <adresář balíčku> [-check-nil] [-contracts:<adresář>] [-trace:<procedura>] [-trace-z3:<soubor>] [parametry pro odin check]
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

Kontrakty a invarianty jsou v souborech s příponou `.proof` v adresáři balíčku, viz [důkazy](proofs.md).
Chování jazyka, které může překvapit, popisují [zvláštnosti Odinu](odin.md). V `list.odin` je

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

Na konci jsou pod `generic and never called, so not verified` [generické procedury](proofs.md#generické-procedury), které v balíčku
nikdo nevolá. O jejich tělech a kontraktech se neví nic. Ostatní generické procedury se počítají jednou a dokázané jsou, jen když
jsou dokázané pro všechna použití.

Návratové kódy jsou 0 (vše je dokázané), 1 (chyby), 2 (bez chyb, ale výsledek stojí na něčem nedokázaném)
a 3 (kontrola nešla spustit).

## Průběh důkazu

`-trace:<procedura>` před obvyklým výstupem vypíše, jak se procedura ověřuje. Jméno je stejné jako v souborech `.proof`,
například `outer.inner`, a `-trace:` beze jména vypíše všechny procedury. Tohle je část výpisu pro `list_destroy` s
chybou z [prvního důkazu](#první-důkaz):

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

Před každým příkazem je to, co se na tom místě ví:

- `owned`: co procedura vlastní. V cyklu nejde použít `owned outside of the loop`, protože to žádný invariant nezmiňuje.
- `shared`: paměť, která je `in` nějakém alokátoru nebo `live`.
- `borrowed`: ukazatele do paměti dosažitelné z něčeho jiného.
- `values`: proměnné a pole vlastněné paměti, které mají stejnou hodnotu jako něco jiného.
- `changed`: alokátory z `context`, které se změnily. Jinde ve výpisu a v hlášeních znamená `context.allocator` ten
  původní.
- `facts`: podmínky, které na této cestě platí.

Pak následuje, co příkaz dělá: `+` přibylo, `-` ubylo (s důvodem), `unfold` nahradí predikát jeho tělem, `join` vrátí do
struktury pole nebo do pole prvek či část, které se vlastnily zvlášť, `elements` je pole, o jehož prvcích začalo něco platit, `check` je kontrakt
nebo invariant, který musí platit, `assume` ten, na který se spoléhá, a `prove` je otázka s odpovědí. `no` samo o sobě
není chyba, ověřovač jen zkusí něco jiného.

Tělo se ověřuje po jednotlivých cestách. `split` znamená, že jsou možné obě odpovědi: cesta pokračuje s tou vypsanou a
některá pozdější s opačnou. Co mají cesty společné, se vypíše jen jednou.

`t12` je hodnota, pro kterou program právě nemá jméno, například předchozí hodnota proměnné. `f()` je výsledek
posledního volání. `static`, `live`, `stack` a `forever` ve `facts` zastupují alokátor statických dat, živé paměti,
lokálních proměnných a globálních proměnných.

Ověřovač nejdřív předpokládá, že cykly nemění ukazatele v [proměnných, jejichž adresa se
používá](proofs.md#adresy-proměnných). Když zjistí, že je některý cyklus mění, napíše to do průběhu a ověří proceduru
znovu od začátku.

`-trace-z3:<soubor>` zapíše do souboru dotazy pro Z3, a to pro všechny procedury, nebo jen pro tu z `-trace`. Komentáře
říkají, ke kterému řádku a podmínce patří. Soubor jde znovu pustit přes `z3 -smt2 <soubor>`, `unsat` znamená `yes` a
`sat` znamená `no`. Hodnoty se tam také jmenují `t12`. Zřejmé odpovědi v souboru nejsou, protože se na ně Z3 neptá. Jsou
v něm i dotazy z hledání [rozporných předpokladů](proofs.md#rozporné-předpoklady), u kterého se do průběhu vypíše jen
výsledek.

Výpis nemění výsledek ani dotazy.

## Větší příklady

V [`examples/text_match`](../../examples/text_match) je nezměněný balíček `core:text/match` a k němu důkazy. Z jeho 41 procedur
je jich dokázaných 38 a zbylé 3 jsou `trusted`:

- `gsub_with` volá ukazatel na proceduru,
- `matcher_match` a `matcher_capture` mají `#no_bounds_check` a opravdu mohou vrátit řetězec mimo meze textu.

Poslední dvě ukazují, proč je potřeba `trusted` kontrakty promýšlet. Nabízí se, že `matcher_capture` vrací část textu,
tedy `ensures return via matcher`. Neplatí to: vzor `hello()` si zapamatuje pozici za `hello`, a když tam text končí,
vrátí `matcher_capture` bajt za jeho koncem. Její kontrakt proto o výsledku nic neslibuje a ověřovač nedovolí ho číst.

V [`examples/slashpath`](../../examples/slashpath) je nezměněný balíček `core:path/slashpath`. Dokázaných je všech jeho 17
procedur a věří se jen kontraktům volaných knihovních procedur. Některé kontrakty říkají méně, než co procedury dělají:

- `clean`, `dir` a `join` mohou vrátit jen začátek alokovaného bloku, který nejde samostatně uvolnit, takže výsledek je jen
  `in allocator`.
- `join` potřebuje `arena(context.temp_allocator)`, viz [stráže](proofs.md#stráže-dočasného-alokátoru).

V [`examples/intrusive_list`](../../examples/intrusive_list) je nezměněný balíček `core:container/intrusive/list`, obousměrný
seznam, jehož uzly jsou pole jiných struktur. Dokázaných je 15 z jeho 22 procedur:

- `iterator_*` a `iterate_*` jsou generické a v balíčku je nikdo nevolá,
- `trusted` jsou `remove_by_proc` a `remove_by_proc_contextless`, protože volají ukazatel na proceduru. Ta nesmí uzel uvolnit, protože ho seznam po volání
  čte.

Kontrakty jsou dlouhé, 153 řádků na 280 řádků kódu. Vyjmenovávají uzly, se kterými každá procedura pracuje, a pomocí
[`old`](proofs.md#hodnoty-před-voláním) i to, co se změnilo a co zůstalo. Volající díky tomu může mít uzly i v lokálních
proměnných.

V [`examples/small_array`](../../examples/small_array) je nezměněný balíček `core:container/small_array`. Všechny procedury jsou
generické, proto přibyl `use.odin`, který je volá. Dokázaných je 19 z jeho 23 procedur včetně všech 5
s `#no_bounds_check`:

- `resize` je `trusted`, protože volá `intrinsics.mem_zero`,
- `push_front`, `pop_front` a `pop_front_safe` jsou `trusted`, protože zapisují přes výsledek `slice`. Ten by podle jejího
  kontraktu mohl vést i na délku pole.

Procedury s `#no_bounds_check` spoléhají na `a.len <= N`, takže to kontrakty vyžadují a zase slibují. `consume` proto
potřebuje i `count >= 0`, pro záporné číslo by zvětšila délku za konec pole.

## Podporovaný kód

- Příkazy: deklarace proměnných, přiřazení, `if`, `switch` (kromě `switch x in y`), `for` s podmínkou nebo
  přes čísla, řezy a pole: `for i in 0 ..< n`, `for x, i in xs`, `for &x in xs`
  (i s `#unroll`), nebo přes [výsledky volání](proofs.md#iterátory) `for x in next(&it)`, `break`, `continue`,
  `fallthrough`, `return`, `defer`, bloky, `when`, `#assert` a volání. Z `when` se ověřuje jen větev, kterou zvolí překladač.
  Deklarovat jde i konstanty, typy a vnořené procedury.
- Výrazy: proměnné, konstanty, hodnoty výčtů, literály, pole struktur, `p^`, `&x`, `&p.pole`, `xs[i]`, `&xs[i]`,
  `xs[i:j]`, `len(xs)`, aritmetika, porovnání a volání. `xs` může být i ukazatel na pole, řez nebo řetězec. Literál řezu
  smí být jen argumentem volání, `f({1, 2})` nebo `f([]int{1, 2})`.
- [Variadické parametry](proofs.md#variadické-parametry) `xs: ..int`, kromě `#c_vararg`.
- Literály struktur a polí pevné délky: `Node{value = 1}`, `Node{first, 1}`, `[2]int{1, 2}`. Typ jde vynechat tam, kde
  ho zná překladač: `n^ = {value = 1}`, `return {}`, `f({value = 1})`. Neuvedená pole struktury jsou nulová. Literál se
  nejdřív celý vyhodnotí a až potom uloží, takže `t = {x = t.y, y = t.x}` pole prohodí. `{}` je nulová hodnota všech
  podporovaných typů.
- Převody mezi čísly, `bool` a výčty: `int(x)`, `cast(int)x`, `transmute(u32)x` a `auto_cast x`. Že se převodem hodnota
  nezměnila, se ví, jen když nový typ obsahuje všechny hodnoty původního. `int` může mít podle cílové platformy 32 nebo
  64 bitů, takže to neplatí pro `int(x)`, kde `x` je `i64`.
- Převody bajtů na řetězec: `string(bytes)`, `cast(string)bytes` a `transmute(string)bytes`.
- Literály dynamických polí `[dynamic]int{1, 2}`, které v Odinu potřebují `#+feature dynamic-literals`.
- Adresy literálů struktur a polí pevné délky `&Node{value = 1}`, kromě hlaviček cyklů a `case`.
- Porovnání alokátorů `a == b`. Když se liší, pořád se neví, jestli používají různé arény.
- Podmíněné výrazy `x if c else y` a `c ? x : y`. Rozdělí cestu stejně jako `if`. Prvky jejich polí pevné délky číst nejde,
  například `(a if c else b)[0]` a `for x in a if c else b`. Překladač totiž pole nekopíruje, takže by byly vidět i pozdější
  změny `a` nebo `b`. Výsledek se musí nejdřív uložit do proměnné.
- `or_return`, `or_break` a `or_continue`, když je poslední hodnota `bool`, výčet nebo ukazatel. Rozdělí cestu stejně
  jako `if`. `or_break` a `or_continue` nesmí být v hlavičce cyklu ani v `case`, protože není na první pohled vidět, ke
  kterému cyklu patří: v inicializaci a podmínce `for` k tomuto cyklu, v jeho kroku, v rozsahu `for x in` a v `case`
  k vnějšímu. Hodnotu lze předem uložit do proměnné nebo výraz přesunout do těla cyklu.
- `min` a `max` čísel a výčtů, také `max(u8)`.
- Globální proměnné kontrolovaného balíčku, jejichž hodnoty neobsahují `cast`, `auto_cast` ani volání, kromě převodů
  jako `u8(5)`, `len`, `min` a `max`. Po `cast` by ukazatel mohl mířit na paměť jiného typu.
- `context.allocator` a `context.temp_allocator`, viz [důkazy](proofs.md#alokátory-z-context). Změnit je jde jen
  samostatným příkazem v bloku, například `context.allocator = a`. Kvůli chybám v překladači to nejde
  - v `defer`: kód za podmíněným `return` by pak mohl použít špatný alokátor
    ([#8218](https://github.com/odin-lang/Odin/issues/8218)),
  - podruhé ve stejném bloku, když je mezi změnami `defer`: odložený příkaz by mohl místo starého alokátoru použít nový
    ([#9021](https://github.com/odin-lang/Odin/issues/9021)).
- Výchozí hodnoty parametrů a výsledků: čísla, `bool`, výčty, řetězce, `nil`, `{}`, `#caller_location`,
  `#caller_expression`, konstanty a oba alokátory z `context`. Argument s jinou výchozí hodnotou, například s globální
  proměnnou, ve které je ukazatel, se musí předat výslovně. U knihovních procedur se znají jen hodnoty zapsané přímo
  v deklaraci, ne konstanty.
- [Generické procedury](proofs.md#generické-procedury) kontrolovaného balíčku a knihoven, včetně `$S/[]$E`, `$N: int`, `$T: typeid`, `where` a
  skupin procedur.
- [Generické struktury](proofs.md#generické-struktury) s konkrétními typy, například `List(int)`, i z jiných balíčků, a v generických
  procedurách s jejich parametry, například `^List($T)` a `^$L/List($T)`. Pro stejná jména v různých balíčcích platí totéž co
  pro ostatní typy, viz níže, jen se jména porovnávají i s argumenty, například `Node(int)`.
- Volaná procedura musí mít kontrakt, třeba prázdný. Vestavěné jsou `new`, `free`, `free_all`, `make` a `delete` pro řezy,
  řetězce a dynamická pole, `copy`, `assert`, `ensure`, `assert_contextless`, `ensure_contextless`,
  `runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD`, která musí být samostatný příkaz v bloku,
  a [procedury pro dynamická pole](proofs.md#dynamická-pole): `append`, `append_nothing`, `inject_at`, `assign_at`, `pop`,
  `pop_safe`, `pop_front`, `pop_front_safe`, `ordered_remove`, `unordered_remove`, `remove_range`, `clear`, `reserve`, `resize`
  a `shrink`. Varianty `non_zero_*` také, ale `non_zero_make` a `non_zero_resize` jen pro prvky bez ukazatelů a `bool`. Několik procedur z `core:slice`, `core:strings`, `core:unicode` a `core:unicode/utf8` má kontrakt v adresáři
  [`contracts`](../../contracts), další jde [doplnit](proofs.md#knihovní-procedury). Kontrakty balíčků, které nejsou
  součástí Odinu, zatím psát nejde.
- Typy z jiných balíčků, i když je program nejmenuje: po `m := match.matcher_init(s, "%a+")` jdou číst pole `m` a psát
  o nich kontrakty. Jejich deklarace ověřovač hledá ve zdrojovém kódu, a to v souborech pro všechny cílové platformy. Když
  jich najde víc, například ve větvích `when`, o typu nic neví.
- `odin check` píše typy bez jména balíčku. Když mají dva různé typy stejné jméno a program používá hodnoty obou, použití
  jejich polí se odmítne. Nevadí, když je druhý typ jen uvnitř cizí struktury a program k němu nepřistupuje.
  Vlastní typ jménem `Allocator` nebo `Allocator_Error` proto nejde použít, ani když program ten z `runtime` nejmenuje.

## Co se zatím neověřuje

- Parametry jiných typů než ukazatel, řetězec, řez, dynamické pole, číslo, `bool`, výčet, alokátor, pole pevné délky a struktura. Paměť, která obsahuje
  jiné typy, například mapy nebo `any`, nejde předat jako [živý parametr](proofs.md#živé-parametry) a uložit je do
  paměti, která je `in a`, také nejde.
- Pole struktur, jejichž typ ověřovač nedokáže zjistit, například `[size_of(T)]u8`: po `new`, deklaraci bez hodnoty nebo
  v literálu, který je neuvádí, se neví, že jsou nulová.
- Zvětšení dynamického pole v globální proměnné.
- `#unroll(n, tail=...)`, kde platí [`#no_bounds_check`](odin.md#no_bounds_check).
- Mapy, `[dynamic; N]T`, pole indexovaná výčtem `[Enum]T`, cykly přes řetězce a `#reverse for`.
- Generické procedury z balíčků, které nejsou součástí Odinu, generická procedura jako hodnota a `size_of` jinde než v podmínce `when`.
- Ostatní převody ukazatelů, řetězců a řezů, `transmute` na `bool`, `x when c else y` a `or_else`.
- Literály řezů mimo volání a literály s poli dostupnými přes `using`.
- Pole konstant, jejichž typem je struktura: konstantu jde použít, ale o jejích ukazatelích a řetězcích se nic neví.
- Složky polí jako `v.x` nebo `v.xy` a porovnání polí, která obsahují ukazatele nebo řetězce.
- Adresy proměnných a polí struktur a prvky řezů a polí, které mohou mít nulovou velikost.
- Globální proměnné, které ukazují na paměť z alokátoru, globální proměnné z jiných balíčků a z bloků `foreign` a ty, které
  mají jiné atributy než `private` a `rodata`. Tvrzení globální proměnné zmiňovat nemohou.
- Pole za `old(...)` a alokátory v něm, viz [důkazy](proofs.md#hodnoty-před-voláním).
- Uvolnění uzlu, který našla jiná procedura, jeho vyjmutí ze seznamu nebo uložení ukazatelů do něj, když je seznam
  vlastněný.
- Invariant, který vlastní seznam a zároveň má ukazatel do něj, například `list(first, a) and n via first`. Cyklus
  proto nemůže seznam procházet a zároveň do něj ukládat ukazatele nebo z něj uzly vyjímat.
- Volání procedur s atributy `deferred_*`, kromě `runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD`.
- Volání procedur s `@(disabled=...)`, pokud je hodnota `true`: [překladač je vynechá](odin.md#disabled), takže by kontrakt
  neplatil. Odmítnou se i tehdy, když ověřovač hodnotu nezná. Rozumí jen konstantám a `!`, `&&` a `||`, takže místo `@(disabled=ODIN_OS != .Linux)` je potřeba deklarovat
  `IS_OTHER :: ODIN_OS != .Linux` a napsat `@(disabled=IS_OTHER)`. Tělo procedury se ověřuje vždy, kromě vypnutých generických.
- Volání `f(g())`, kde `g` vrací několik hodnot a každá je jeden argument. Hodnoty se musí nejdřív uložit do proměnných.
- Vypůjčení z literálu řezu, například `find_name({"a", "b"})` s `ensures live return`.
- Předání vlastněného řezu nebo pole, o jehož [prvcích](proofs.md#ukazatele-v-prvcích) se nic neví a mohou obsahovat ukazatele, jako
  živého parametru a jeho převod na `in a`.
- Alokátor, jehož stav leží v paměti [`#no_alias`](proofs.md#parametry-s-no_alias) parametru, například
  `f(&arena, virtual.arena_allocator(&arena))`. Ověřovač o tom stavu neví.
- Alokátor, který není parametrem procedury ani z jejího `context` a jehož `arena` procedura nevlastní.
- Ostatní pole `context` a přiřazení do celého `context`.
- Kontrakty, které mohou platit až po rozbalení více než 16 predikátů, viz
  [rozporné předpoklady](proofs.md#rozporné-předpoklady).
- Procedury s více než 10 000 cestami. Každé `if`, o kterém nejde rozhodnout, může jejich počet zdvojnásobit,
  `switch` ho může vynásobit počtem svých větví. Když je v proceduře chyba, hledají se další chyby jen na prvních
  50 cestách.
