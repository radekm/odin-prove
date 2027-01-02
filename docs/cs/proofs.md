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

- `owns p from a`: `p` vznikl v `a` a nikdo jiný ho nevlastní. U ukazatele to znamená „mám tu paměť“: `p` není `nil` a jde uvolnit
  pomocí `free(p, a)`. U [řezů, řetězců](#řezy-a-řetězce) a [dynamických polí](#dynamická-pole) to znamená „mám celý blok, pokud
  nějaký je“: `p` smí být `nil` a jde uvolnit pomocí `delete`. Když `nil` být nesmí, píše se `p != nil and owns p from a`.
- `owns p`: totéž, ale není znám alokátor, takže `p` nejde uvolnit. Může to být i adresa
  [lokální proměnné](#adresy-proměnných), [pole struktury](#adresy-polí) nebo [prvku](#půjčení-prvku-nebo-části) a u řezu jen
  jeho část.
- `p in a`: `p` jde používat, dokud se `a` neresetuje. Je to `nil`, prázdný řetězec, neměnná statická data, například
  řetězcový literál, nebo ukazuje do paměti získané z `a` od jejího posledního resetu. Nikdy nedovoluje `free`. Ukazatele
  přečtené z takové paměti jsou také `in a` a uložit do ní jde jen ukazatele, které jsou `in a`. Adresa globální
  proměnné `in a` není. `p` smí být i struktura nebo pole, pak to platí pro všechny ukazatele v nich, viz
  [níže](#struktury-v-aréně).
- `p via x`: `p` ukazuje do paměti dosažitelné z `x`, tedy tam, kam se od `x` dá dojít přes libovolný počet ukazatelů. Může to
  být samotné `x`, `x.next.next`, adresa pole `&x.next.value` nebo část řetězce `x.name[1:]`. `p` jde používat, dokud tato
  paměť platí, a také to může být `nil`, prázdný řetězec nebo neměnná statická data. `x` není alokátor. V `ensures` to musí být
  [živý parametr](#vrácení-ukazatele-ze-živého-parametru) nebo
  [paměť, kterou dostane volající](#vrácení-ukazatele-do-paměti-kterou-dostane-volající), v invariantu smí být i
  [vlastněné](#vlastněná-paměť-v-cyklu). V `requires`, `borrows` a predikátech `via` být nesmí. `p` smí být i struktura nebo
  pole, pak to platí pro všechny ukazatele v nich.
- `live p`: paměť, na kterou `p` ukazuje, drží volající živou po celé volání, stejně jako u [živých parametrů](#živé-parametry).
  V `requires` a `borrows` se píše jen o hodnotě za vlastněným ukazatelem, například `live p^`, viz
  [níže](#živé-hodnoty-za-vlastněným-ukazatelem). `p` smí být i struktura nebo pole.
- `each x in xs: A`: `A` platí pro každý prvek `x` řezu, dynamického pole nebo pole pevné délky `xs`, viz
  [níže](#tvrzení-o-prvcích). Víc tvrzení musí být v závorce. Když je v `A` `owns`, má každý prvek svou vlastní paměť, viz
  [vlastněné prvky](#vlastněné-prvky).
- `each x in xs[i:j]: A`: jen pro prvky od `i` do `j`.
- `arena(a)`: nikdo jiný `a` nepoužívá, takže je dovolené `free_all(a)`, viz [níže](#arény).
- `A and B`: platí obojí a žádnou paměť nevlastní obě části zároveň, viz [níže](#and).
- `A or B`: když neplatí `A`, platí `B`. `A` smí být jen porovnání nebo `bool`, viz [níže](#or).
- `A ==> B`: když platí `A`, platí `B`. `A` smí být jen porovnání, `bool`, nebo několik takových spojených `and`, viz
  [níže](#implikace).
- `==`, `!=`: ukazatel, řez, dynamické pole, řetězec nebo výčet s `nil`, dva ukazatele stejného typu, nebo řetězec s
  `""`. Prázdný řez nebo řetězec nemusí být `nil`, viz [níže](#řezy-a-řetězce).
- `==`, `!=`, `<`, `<=`, `>`, `>=`: dvě celá čísla, například `s.len <= 8` nebo `return < len(xs)`, viz [níže](#čísla).
- `x`, `!x`: `x` typu `bool` je `true`, nebo `false`.
- `name(...)`: predikát deklarovaný ve stejném balíčku. Když používá sám sebe nebo později deklarovaný predikát, musí
  tomu použití předcházet `owns` ukazatele, nebo musí být v [`each`](#each-v-predikátech) o řezu nebo dynamickém poli.
  Alokátory v predikátu musí být jeho parametry.

Tvrzení smí číst jen paměť, kterou samo vlastní díky předchozímu `owns`. `owns n from a and list(n.next, a)` je tedy
v pořádku, ale v `list(n.next, a) and owns n from a` se `n.next` přečíst nedá.

### Jména

Jméno znamená totéž co v Odinu na tom samém místě a má hodnotu, která platí právě tehdy, kdy tvrzení: v `requires` při volání,
v `ensures` při návratu a v invariantu na začátku iterace. Když to nestačí, jde říct přesně, co se myslí:

- `param(x)` je parametr `x`, i když ho v těle zakrývá lokální proměnná. Po běžném `n := n` se invariant píše
  `n via param(n)`, kde jen první `n` je lokální proměnná.
- `return(x)` je pojmenovaný výsledek, `return(0)` první výsledek a `return(1)` druhý. Samotné `return` je zkratka za
  `return(0)`. Výsledky beze jména se v invariantech použít nedají.
- `index(x)` je index prvku, kterým cyklus `for x in xs` pokračuje. Smí být jen v invariantech toho cyklu, viz
  [vlastněné prvky](#vlastněné-prvky).
- `old(p^)` je hodnota, která za ukazatelem byla při zavolání procedury. Znamená to totéž v `ensures` i v invariantech, nikdy to
  není hodnota před cyklem ani z předchozí iterace. Kde smí být, popisuje část [níže](#hodnoty-před-voláním).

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

Když `rest^` je při volání `"one two"`, vrátí procedura `"one"` a v `rest^` nechá `"two"`. Výsledek tedy není v `rest^`, ale
v `old(rest^)`. Pro samotný parametr `old` potřeba není, protože parametry se v Odinu měnit nedají. Uvnitř `old` smí být jen
parametry a hodnoty za nimi, zakrytý parametr se píše `old(param(rest)^)`.

Přesnější název by byl `at_proc_start`. `old` se používá proto, že se tak jmenuje i v jiných ověřovačích a jazycích, například
v Dafny, Viperu a Eiffelu.

### `and`

Paměť má jen jednoho vlastníka, takže `owns p from a and owns q from a` znamená i to, že `p` a `q` jsou různé bloky. Jinak
by `free(p, a)` a po něm `free(q, a)` mohlo uvolnit tentýž blok dvakrát. Ze stejného důvodu
`owns n from a and list(n.next, a)` znamená, že `n` není ve zbytku seznamu.

Týká se to jen `owns`, `arena` a predikátů, které je obsahují. `in`, `via`, `live`, porovnání a `bool` nic nevlastní:

- `p in a and q in a`: `p` a `q` se smí rovnat.
- `owns p from a and p != nil`: obě části mluví o `p`, vlastní ho jen první.
- `owns p from a and owns p from a`: neplatí nikdy.
- `arena(a) and arena(b)`: `a` a `b` jsou různé arény.

Několik `requires` a `borrows` jedné procedury znamená totéž jako jedno s `and`, záleží tedy i na jejich pořadí. Stejně je
to s několika `ensures` a s několika invarianty jednoho cyklu.

### `or`

Když `A` platí, `A or B` o `B` nic neříká. `n == nil or owns n from a` tedy znamená, že buď je `n` `nil` a nevlastní se
nic, nebo `n` není `nil` a vlastní se.

Ověřovač pokračuje pro každou možnost zvlášť, takže je musí umět rozlišit. Porovnání a `bool` se rozhodnout dají,
vlastnictví ne: za běhu nic neříká, která část `owns p from a or owns q from a` platí, takže by nešlo uvolnit ani jeden
z ukazatelů. Proto vlevo nesmí být `owns`, `in`, `live`, `arena`, predikát ani `and`.

Možností může být víc, všechny kromě poslední musí být porovnání nebo `bool`: `p == nil or p == q or owns p from a`.

### Implikace

`A ==> B` znamená, že když platí `A`, platí `B`. O případu, kdy `A` neplatí, neříká nic. Kontrakt tak může záviset na parametru
nebo na jiném výsledku:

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

Po `base(path)` volající ví, že výsledek je část `path`, po
`base(path, true, a)` může výsledek uvolnit. Po `n, ok := create(a)` může `n` uvolnit jen tam, kde zkontroloval `ok`. V cyklu,
který `n` uvolňuje, může být invariant `!is_freed ==> owns n from a`.

Stejně jde použít chybu nebo jiný výčet, `nil` je jeho nulová hodnota, tedy žádná chyba:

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

Ostatní hodnoty výčtu tvrzení rozlišit neumí. Program je porovnávat smí: po `err == .None` se ví totéž co po
`err == nil`.

- `==>` váže slaběji než `and` a `or`, takže `n != nil ==> owns n from a and nodes(n.next, a)` závorky nepotřebuje. Naopak
  v `owns b and (err == nil ==> owns n from a)` nutné jsou.
- `ok and err == nil ==> owns n from a` platí, jen když platí obě podmínky. `or` vlevo být nesmí.
- `A ==> B` je totéž co `!A or B`. Pro `nil` se lépe čte `n == nil or owns n from a`, pro `bool` a chyby `==>`.
- `else` není potřeba, druhá možnost je další řádek s opačnou podmínkou jako u `base`.

### Čísla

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

Porovnávat jde celá čísla s nejvýše 64 bity. Na obou stranách smí být:

- parametr, výsledek, proměnná nebo pole struktury, i v `old(...)` a `index(x)`,
- číslo v desítkové soustavě, i záporné,
- `len(xs)` řezu, řetězce nebo pole. `len` je vždy vestavěná, i když má balíček vlastní proceduru toho jména,
- celočíselná konstanta balíčku nebo procedury a `N` z generického parametru, jako je `$N` v `^Ring($N, $T)`. V kontraktech knihovních
  procedur konstanty použít nejde, jen `N`.

Typy musí být stejné jako v Odinu, `int` s `u8` porovnat nejde. Aritmetika v tvrzeních být nesmí a místo `0 <= i < n` se píše
`0 <= i and i < n`.

- Pro čtení paměti platí totéž co jinde: `s.len` přes ukazatel jde přečíst, jen když tomu předchází `owns s`.
- Čísla v paměti smí volaný změnit, i když ji má jen jako [živý parametr](#živé-parametry). Po volání se o nich proto ví jen to, co
  slibuje `ensures` nebo `borrows`. Když volající potřebuje původní hodnotu, musí kontrakt říkat `s.len == old(s.len)`.

Co ví ověřovač o aritmetice v programu:

- Výsledek `x + y` a `x - y` zná přesně, když je dokázané, že se vejde do svého typu. Stačí k tomu i to, že není větší než jiná hodnota
  téhož typu, například délka řezu: po `i < len(xs)` se `i + 1` vejde vždy. Jinak by výsledek mohl přetéct a neví se o něm nic. `int`
  má podle cílové platformy 32 nebo 64 bitů, takže se počítá s 32.
- O výsledcích `*`, `/`, `%` a dalších operací neví nic.
- Stejná operace se stejnými operandy dá pokaždé stejný výsledek, i když se neví jaký.

## Arény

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

Procedura smí alokovat z každého alokátoru, který má jako parametr, a volající zaručuje, že se aréna během volání
neresetuje. Ukazatele, které byly `in a` před voláním `insert`, proto zůstanou `in a`. Když kontrakt obsahuje
`requires arena(a)` nebo `borrows arena(a)`, smí procedura arénu i resetovat, takže po volání nejde použít nic, co z ní
pochází, kromě toho, co vrátí `ensures`.

Po `free_all(a)` se ztratí vše z `a`: ukazatele `in a`, `owns p from a` i predikáty s parametrem `a`. Ztratí se také
`owns p` bez alokátoru, protože ta paměť může být z `a`. Paměť z jiného alokátoru `b` zůstane živá, jen když je jisté,
že `b` je jiná aréna. Různé hodnoty `Allocator` mohou používat stejnou arénu, takže jisté to je, jen když jde `b`
používat nezávisle: je to jiný parametr, nebo procedura vlastní i `arena(b)`. Alokátor přečtený ze struktury nestačí.

`owns p from a` se změní na `p in a`, když je to potřeba, například když se `p` uloží do paměti, která je `in a`. Zpátky
to nejde a `p` už nejde uvolnit samostatně. Vše, na co `p` ukazuje, musí být také `in a`, takže se s ním převedou i
bloky vlastněné jeho poli. Celé seznamy, stromy a pole s vlastněnými prvky se převedou najednou, když z definice predikátu
nebo z `each` plyne, že vše dosažitelné je z `a`, viz [níže](#převod-prvků-do-arény).

Obsah paměti, která je `in a`, si ověřovač nepamatuje, protože ho mohou změnit jiné ukazatele. Dvě čtení `n.child` mohou
dát různé hodnoty, takže kontrola na `nil` musí použít lokální proměnnou, když je zapnuté `-check-nil` nebo když
výsledek potřebuje kontrakt. Alokátor do takové paměti uložit jde, ale po přečtení ho použít nejde.

### Struktury v aréně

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

`return in a` u struktury znamená totéž co `return.name in a` a to samé pro `return.tags`. Platí pro všechny ukazatele, řezy a
řetězce v ní, i ve vnořených strukturách a polích pevné délky. Čísla v ní být smí, o těch to nic neříká.

- Struktura sama je hodnota a v aréně být nemusí. `item^ in context.allocator` v `rename` mluví jen o tom, co je ve struktuře, paměť
  pro `item` popisuje `owns item`.
- O struktuře, ve které žádné ukazatele nejsou, je takové tvrzení chyba, kromě
  [generických procedur a predikátů](#generické-struktury).
- Když je v ní typ, který ověřovač nezná, například mapa, dokázat to nejde.

### Alokátory z `context`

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

`context.allocator` a `context.temp_allocator` jde v kontraktech používat jako další dva parametry každé procedury, kromě
těch, které `context` nemají, například `proc "contextless"`. Volající předá svoje aktuální. V `requires`, `borrows` a
`ensures` znamenají hodnoty při volání, i když je procedura změní. V invariantech znamenají aktuální hodnoty.

Změna jako `context.allocator = a` platí do konce bloku. Odložené příkazy používají alokátor z místa, kde je `defer`, takže
`defer free(n)` v příkladu uvolní `n` původním alokátorem.

Procedura, která resetuje `scratch`, neví, jestli volající jako `scratch` nepředal `context.temp_allocator`, nebo dokonce
`context.allocator`. Co ví, proto záleží na jejím kontraktu:

- Když kontrakt `context.allocator` nezmiňuje, může to být stejná aréna jako `scratch`. Procedura z něj alokovat smí, ale
  `free_all(scratch)` tuto paměť ztratí také.
- Když ho kontrakt zmiňuje, musí volající předat jinou arénu, stejně jako u každého jiného parametru.

Totéž platí pro `context.temp_allocator`. V tomto příkladu výsledek reset přežije, protože `ensures` zmiňuje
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

`build(context.temp_allocator)` je tedy v pořádku a `build(context.allocator)` je chyba. Když o `context.allocator` není co
jiného říct, například v proceduře, která jen zavolá `build` a výsledek uvolní, stačí `requires nil in context.allocator`.
`nil` je v každém alokátoru, takže ho to jen zmíní.

`main` a procedury s `@(test)` vlastní `arena(context.temp_allocator)` od začátku a jejich `context.allocator` je jiná aréna.
`requires` mít nemohou, takže se to nikde nepíše. Cyklus invariant potřebuje i tak:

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

Když `main` zavolá jiná procedura, musí tu arénu vlastnit a přijde o ni.

### Stráže dočasného alokátoru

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

Stráž na konci bloku uvolní vše, co se od ní alokovalo z `context.temp_allocator`. Ověřovač ji bere jako
`free_all(context.temp_allocator)` odložené na tom místě, takže arénu je potřeba vlastnit a po bloku nejde použít ani starší
paměť z ní.

Aréna je potřeba, i když stráž starší paměť zachová: `a` může být jiný `Allocator`, který si paměť bere z dočasného, například
`mem.Tracking_Allocator`. `ignore` je pak `false` a výsledek by se na konci bloku uvolnil. S `arena(context.temp_allocator)`
musí volající předat jinou arénu.

Po `free_all(context.temp_allocator)` mezi stráží a koncem bloku tam program může skončit na `assert` z `base:runtime`.
V takovém případě se proto nesmí použít `-disable-assert`.

## Procedury

- `requires` musí platit při volání procedury, `ensures` při návratu a `borrows` v obou případech. Příkazy
  odložené pomocí `defer` se provedou ještě před návratem.
- Kontrakty platí i pro výchozí hodnoty parametrů. Tělo na ně spoléhat nemůže, volající smí předat cokoliv jiného.
- Výsledky jde použít v `ensures` a v invariantech, viz [jména](#jména).
- Ukazatele, řetězce a řezy v parametrech, které nejsou v `owns`, `in` ani v predikátu v `requires` nebo `borrows`, musí
  být živé po celé volání, viz [níže](#živé-parametry).
- K paměti parametru s `#no_alias` nesmí z argumentů vést jiná cesta, viz [níže](#parametry-s-no_alias).
- Vnořené procedury se píšou jako `outer.inner`.
- Tělo `trusted proc` se neověřuje a procedura se vypíše jako nedokázaná.
- `main` a procedury s `@(init)`, `@(fini)` nebo `@(test)` nesmí mít `requires` ani `borrows`.

### Knihovní procedury

Kontrakty procedur z `base`, `core` a `vendor` se píšou do zvláštního adresáře, který se předá přes `-contracts:<adresář>`.
Balíček určuje cesta: `core/strings.proof` patří ke `core:strings`, `core/unicode/utf8.proof` ke `core:unicode/utf8`.

```
trusted proc trim_space:
    ensures res via s

trusted proc has_prefix:
```

Jména parametrů a výsledků jsou ve zdrojovém kódu knihovny. U skupiny procedur, například `strings.builder_make`, má
kontrakt ta, která se opravdu volá, její jméno řekne hlášení. Smí tam být jen `trusted proc`, predikáty zatím ne. Kontrakt,
který už dodává ověřovač, nahradit nejde.

Kontraktu se věří, takže když neplatí, ověřovač přijme i chybný program. I prázdný kontrakt něco slibuje, a to pro každé
volání:

- Procedura neuvolní nic, co dostala, a nepoužívá paměť, která nemusí být živá.
- Do paměti z parametrů neuloží žádné ukazatele a žádný ukazatel z parametrů si nenechá po návratu.
- Neresetuje žádnou arénu, ani `context.temp_allocator`.

`owns res from allocator` slibuje, že `res` je celý blok. Pro `strings.split_n` to neplatí, protože může vrátit jen část
alokovaného řezu. Procedury, které zapisují do `^strings.Builder`, potřebují `borrows owns b and owns b.buf`, protože builder
obsahuje [dynamické pole](#dynamická-pole).

Kontrakt [generické procedury](#generické-procedury) se také píše jen jednou a použije se pro všechny typy:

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

`slice.sort` prvky přesouvá, takže řez musí volající vlastnit, i když jsou v něm jen čísla.

### Variadické parametry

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

`others` je v kontraktu i v těle obyčejný řez `[]string`. `f(1, 2)` znamená totéž co `f({1, 2})`, `f()` předá prázdný řez a `f(..xs)`
předá `xs`.

Řez s jednotlivými argumenty leží na zásobníku volajícího a po volání zaniká. Výsledek z něj proto vypůjčený být nemůže:
`longest(name, name)` zatím ověřit nejde, `longest(name, ..names)` ano.

### Živé parametry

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

Kontrakt o `n` nic neříká, takže volající zaručuje, že `n` a vše, co je z něj dosažitelné, je živé po celé volání.
Procedura to nesmí uvolnit, vrátit jako `in a` ani číst v tvrzení. Uložit tam smí jen čísla, `bool`, výčty a struktury
z nich, takže volající ví, že se ukazatele nezměnily.

Volající smí předat vlastněný blok, paměť, která je `in a`, nebo svůj vlastní živý parametr. Nesmí to být paměť, kterou
totéž volání přebírá: z alokátoru, pro který potřebuje `arena`, nebo blok, který potřebuje vlastnit. Predikát musí
o všech ukazatelích ve své paměti říct, že jsou živé. Pro `Node` s poli `next: ^Node` a `name: string` nestačí
`n == nil or (owns n from a and list(n.next, a))`, chybí `n.name in a`.

Čísla, `bool` a výčty volaný měnit smí. Když predikát závisí na těch ve své paměti, například
`n.is_freed ==> n.data == nil`, musí ho volající po volání znovu dokázat.

Každé pole struktury předané hodnotou se posuzuje zvlášť: s `requires owns pair.first from a` je živé jen `pair.second`.

### Vrácení ukazatele ze živého parametru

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

V `ensures` musí být za `via` živý parametr, jeho pole, například `view.node`,
[`old`](#živé-hodnoty-za-vlastněným-ukazatelem), nebo
[paměť, kterou dostane volající](#vrácení-ukazatele-do-paměti-kterou-dostane-volající).
S pouhým `ensures live return` by výsledek mohl být i z `name`, takže by ho volající nemohl použít po ztrátě paměti, ve které
je `name`.

Co ví volající o výsledku, záleží na tom, kde je argument `first`:

- Když platí `first in a`, je i výsledek `in a`.
- Když je `first` ze živého parametru volajícího, je výsledek ze stejného parametru.
- Když je `first` vlastněný, přímo nebo predikátem, je výsledek z této paměti vypůjčený.

Přes vypůjčený ukazatel jde číst a ukládat čísla, `bool`, výčty a struktury z nich a jde ho předat jako živý parametr.
Ukazatele, které se přes něj přečtou, jsou také vypůjčené. Nejde ho uvolnit ani přes něj uložit ukazatel, a to ani `nil`.

Ověřovač neví, který uzel se našel, takže ukazatel nejde použít poté, co se s kteroukoliv částí paměti, která byla při
volání dosažitelná z `first`, stane jedno z toho:

- uvolní se, převede se do arény, nebo se resetuje aréna, ze které je,
- převezme ji volání, i když ji má jen v `borrows`, nebo invarianty cyklu,
- uloží se do ní ukazatel. Přes `found.next` by pak šlo číst paměť mimo původní seznam.

```
found := find(first, "x")
if found != nil {
	found.value = 1
	free(first, a)
	found.value = 2 // chyba, mohl se najít `first`
}
```

Když má být vypůjčený ukazatel `in a`, například ve výsledku nebo při uložení do paměti, která je `in a`, převede se do `a`
všechno, z čeho je vypůjčený. Musí to být celé vlastněné z `a`, nebo už `in a`.

V cyklu jde vypůjčený ukazatel používat i bez invariantu, pokud invarianty nevlastní paměť, ze které je vypůjčený.

### Živé hodnoty za vlastněným ukazatelem

Některé procedury vrátí kus textu a proměnnou volajícího posunou na zbytek. V `core:text/match` tak funguje `gmatch`,
zjednodušeně:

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

`live rest^` v `borrows` říká, že text, na který `rest^` ukazuje, drží volající živý po celé volání. `next_char` tedy
vlastní jen proměnnou s řetězcem, ne samotný text: `rest^` smí přepsat, ale text nesmí uvolnit. Bez tohoto tvrzení by
kontrakt napsat nešel:

- Bez `owns rest` je `rest` [živý parametr](#živé-parametry), takže přes něj nejde uložit řetězec.
- S pouhým `borrows owns rest` se neví, jestli je text živý. `next_char` by ho nemohla číst a `count_chars` by nemohl
  použít `c` ani `rest`.
- `rest^ in a` potřebuje alokátor, který procedura nemá, a text ani nemusí být z arény.

Samo od sebe to pro vše za `owns` platit nemůže. Procedura, která uvolní seznam a má `ensures owns list`, nechá
v `list.first` ukazatel na uvolněnou paměť.

- `requires live p^`: paměť, na kterou ukazují ukazatele v `p^`, a vše, co je z ní dosažitelné, je živé po celé volání.
  Platí pro ni totéž co pro živý parametr, procedura ji nesmí uvolnit ani do ní uložit ukazatel.
- `borrows live p^`: navíc při návratu ukazují ukazatele v `p^` do některé paměti, kterou volající drží živou po celé volání,
  nebo jsou `nil` či statické. Po pouhém `requires` volající o nových ukazatelích neví nic.
- `p^ via old(p^)` v `ensures`: ukazatele v `p^` při návratu ukazují do stejné paměti jako při volání.
- `owns p` musí předcházet, protože tvrzení čte `p^`. Do predikátu `live` napsat nejde.

Volající o výsledku i o novém `rest^` ví totéž, jako kdyby je procedura vrátila ze živého parametru: jsou vypůjčené
z paměti, na kterou `rest^` ukazoval při volání, protože jinou živou paměť `next_char` nedostala. Pojistí to i proti tomuto:

```
bad_count :: proc(s: string, a: Allocator) {
	rest := s
	c := next_char(&rest)
	delete(s, a)
	if c == "x" { // chyba, `c` je část `s`
		return
	}
}
```

```
proc bad_count:
    requires owns s from a
```

U struktury mluví `live matcher^` o všech polích najednou, ale nerozlišuje je. Když se kterákoliv část té paměti ztratí,
nejde použít výsledek ani žádné z polí. Procedura naopak smí ukazatele mezi poli přesouvat. Když je potřeba pole rozlišit,
píše se každé zvlášť:

```
proc next_match:
    borrows owns matcher and live matcher.text and live matcher.pattern
    ensures return via old(matcher.text) and matcher.text via old(matcher.text)
    ensures matcher.pattern via old(matcher.pattern)
```

Totéž je potřeba, když má procedura i další živý parametr. S pouhým `borrows live rest^` by nové `rest^` mohlo být i z něj,
takže by po jeho ztrátě nešlo použít:

```
proc skip_prefix:
    borrows owns rest and live rest^
    ensures rest^ via old(rest^)
```

Když je tím dalším argumentem literál řezu, například `skip_any(&rest, {"a", "b"})`, musí být místo `borrows live rest^` jen
`requires live rest^`. Literál leží na zásobníku, takže z něj nic zůstat nesmí.

Cyklus, který `next_char` volá na proměnnou z parametru, potřebuje v invariantu obojí: `owns rest and live rest^`.
S více živými parametry je přesnější `rest^ via old(rest^)`.

### Vrácení ukazatele do paměti, kterou dostane volající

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
	other := add_name(&b, "Adam") // `b.buf` se mohlo přesunout
	if name == other { // chyba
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

V `ensures` smí být `x` v `p via x` i paměť, kterou volající dostane zpátky přes `borrows` nebo kterou dostane přes `ensures`.
Znamená hodnotu při návratu: `write_string` mohla `b.buf` přesunout do nového bloku a výsledek je v něm.

Volající má výsledek vypůjčený z `x` a platí pro něj totéž, jako když je vypůjčený ze
[živého parametru](#vrácení-ukazatele-ze-živého-parametru). `name` proto nejde použít po dalším `add_name` a uzel z
`get_or_insert` nejde použít poté, co se seznam nebo jeho část uvolní, převezme je další volání, nebo se do nich uloží ukazatel.

- Výsledek musí být v paměti, kterou `ensures` nebo `borrows` vrací tvrzeními o `x` nebo o něčem v něm. Pro `x` rovné `list` je
  to například `owns list` a `nodes(list.first, a)`. Když může být i jinde, je to chyba procedury. Když o `x` žádné tvrzení
  nemluví, kontrakt se odmítne.
- Všechny ukazatele v paměti, na kterou výsledek ukazuje, musí být živé a také v této paměti. Když predikát o `n.name` říká
  `n.name in a`, patří k `list` i paměť z `a`.
- `x` smí být jiný výsledek: `ensures nodes(first, a) and last via first`.
- Užší `x` je přesnější. `return via b.buf` nemůže být samotný builder a `return via list.first` nemůže být samotný seznam.
  U druhého z nich potřebuje cyklus proměnnou, `first := list.first` a `invariant n via first`, protože invariant za `via`
  `list.first` přečíst nemůže.
- Když je `x` struktura, jejíž jedna část je vlastněná a jiná jen živá, může být výsledek z obou. Volající ho nesmí použít po
  ztrátě kterékoliv z nich.
- Když je `x` jen živé díky `borrows live rest^`, musí se dál psát `old(rest^)`, viz [výše](#živé-hodnoty-za-vlastněným-ukazatelem).

### Hodnoty před voláním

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

`n.next == old(list.first)` říká, že `n.next` je uzel, na který ukazovalo `list.first`, když se `push` zavolala. Bez toho by se
`two_variables` odmítla: po druhém volání by vlastnila `b.next`, ale nevěděla by, že je to `&a`, takže by na konci chybělo
vlastnictví `a`.

- `old` smí být v porovnáních, jako `bool` (`old(list.is_shared) ==> ...`), za `owns`, v argumentech predikátů a vpravo od `via`,
  ale jen v `ensures` a v invariantech.
- `owns old(list.first)` vrátí paměť, kterou po volání nic jiného nepojmenuje, jako v `clear_list`.
- Číst může jen paměť, kterou `requires` nebo `borrows` vlastní přímo pomocí `owns`. Po `requires nodes(list.first, a)` jde napsat
  `old(list.first)`, ale ne `old(list.first.next)`.
- Když se paměť vlastní jen někdy, potřebuje podmínku i `ensures`. Proto je před `old(list.first.next)` podmínka `n.next != nil`.
- Je to jen hodnota. `return == old(list.first)` neříká, že je ta paměť ještě živá, k tomu je potřeba i `owns`.
- `borrows owns n` o polích `n` po volání neříká nic, ani když je procedura nemění. Když je volající potřebují, musí být
  v kontraktu `n.next == old(n.next)`.
- Za `old(x)` nesmí být pole: `old(list.first.next)` je hodnota před voláním, současnou hodnotu pole původního uzlu zatím napsat
  nejde. V `old` nesmí být ani alokátory.

### Parametry s `#no_alias`

```
set :: proc(#no_alias a: ^int, b: ^int) -> int {
	a^ = 1
	b^ = 2
	return a^
}

use_set :: proc() {
	x, y: int
	set(&x, &y)
	set(&x, &x) // chyba
}

push :: proc(#no_alias n: ^Node, list: ^List) {
	n.next = list.first
	list.first = n
}

push_twice :: proc() {
	list: List
	n: Node
	push(&n, &list)
	push(&n, &list) // chyba, k `n` vede i `list.first`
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

`#no_alias a` slibuje překladači, že se během volání nikdo nedostane do paměti `a` jinak než přes `a`. Když slib neplatí, program
může s optimalizacemi počítat špatně: `set(&x, &x)` by s `-o:speed` vrátilo 1, viz [zvláštnosti Odinu](odin.md#no_alias).

V důkazu se nic nepíše, slib je v kódu. Ověřovač ho kontroluje u každého volání, pro každý takový parametr zvlášť:

1. Když je argument `nil` nebo prázdný, není co kontrolovat. Prázdné dynamické pole může mít kapacitu, takže u něj to platí jen pro
   `nil`.
2. Jinak musí volající jeho paměť vlastnit. Je to jen to, na co ukazuje samotný parametr: u `^Node` jeden uzel, u `[]int` prvky řezu
   a u `^[]int` nebo `^[dynamic]int` jen hlavička, ne prvky.
3. Všechno ostatní, kam se dá z argumentů dojít, musí být živé i bez této paměti. Patří sem i ukazatele uvnitř ní, takže
   `n.next` nesmí vést zpátky na `n`.

Volaná procedura o tom nic neví a její kontrakt může být jakýkoliv. Kontroluje se to u volajícího, protože i vlastněná paměť může mít
dvě jména: v `push_twice` má `n` jednoho vlastníka, ale po prvním volání na něj ukazuje i `list.first`.

Ukazatel, o kterém se neví, kam vede, je také chyba. Kontrakt volajícího to musí říct:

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

Bez `live list.first` by `count(list)` byla chyba, `list.first` by mohlo vést zpátky do `list`.

- Živý parametr ani paměť, která je `in a`, jako `#no_alias` argument předat nejdou. Živý parametr může být i adresa globální
  proměnné, kterou volaná procedura používá jménem. Nejde předat ani řetězcový literál.
- Odmítne se i volání, při kterém by se druhá cesta nepoužila nebo by se přes ni jen četlo. Z kontraktu se to nepozná.
- [Vestavěné procedury](#dynamická-pole) jako `append` mají vlastní pravidla.

### Generické procedury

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
	release(new(int), context.allocator) // chyba, `new` mohlo vrátit `nil`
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

Kontrakt se píše jen jednou, ale tělo se ověří zvlášť pro každé použití s jinými typy. `store` se tedy ověří pro `T = int` a pro
`T = string`, `release` pro `T = []int` a pro `T = ^int`. Z `when` se použije jen větev zvolená pro tyto typy. V chybách je
napsané, pro které typy důkaz selhal, například `with T = ^int: ...`. Když selže na stejném místě pro víc typů, vypíše se to jednou.

- `owns x` znamená totéž, jako kdyby byl typ napsaný přímo. `release` tedy může dostat `nil` řez, ale ne `nil` ukazatel.
- `x in a`, `x via y` a `live x` platí vždy, když typ `x` neobsahuje ukazatele. Jinak by `store(1, a)` nešlo zavolat. Mimo
  generické procedury a [predikáty](#generické-struktury) je takové tvrzení chyba, protože nic neříká.
- `owns x` pro číslo nebo strukturu se odmítne.
- `$N` jde v kontraktu použít jako každý jiný parametr, `$T: typeid` ne.
- Procedura, kterou v balíčku nikdo nevolá, se neověří. Souhrn ji vypíše jako `generic and never called`.
- Smyčky se číslují podle zdrojového kódu, i když jsou ve větvi `when`, která se nepoužije.

### Generické struktury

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

Typy parametrů predikátu se píšou stejně jako v Odinu: `^Node($T)`, `^Ring($N, $T)`, `[]$T`, `$T` nebo konkrétní `^Node(int)`. `$T` stojí
u prvního výskytu, další jsou jen `T`, například `predicate found(n: ^Node($T), value: T)`. Procedury, které generické nejsou,
používají generické predikáty stejně.

- Typ se odvodí z argumentů. `nodes(nil, a)` je proto chyba, stejně jako volání generické procedury s `nil`.
- Predikát se kontroluje zvlášť pro každé použití s jinými typy a v chybách je napsané, pro které, například
  `with T = int: ...`. Tělo generického predikátu, který nikdo nepoužívá, se nekontroluje.
- `n.value in a` platí vždy, když `T` neobsahuje ukazatele, stejně jako v generických procedurách. Jeden predikát tak stačí pro
  `List(int)` i `List(string)`.
- `owns n.value from a` se pro číslo odmítne. Predikát s ním může mít parametr `^Node([]$E)` a používat se jen pro řezy.
- Argumenty v důkazu smí být jen typy a celá čísla, bez jmen: `^Ring(4, int)`, ne `^Ring(N = 4, T = int)`. Specializace
  `$L/List($T)` tam také není, stačí `List($T)`.

Kontrakt je zatím jeden, takže s hodnotami se pro všechny typy zachází stejně. S `n.value in a` nejde řetězce ze seznamu
uvolnit jednotlivě, s `owns n.value from a` nejde použít `List(int)`.

### Rozporné předpoklady

Z rozporu plyne cokoliv. S `requires p == nil and p != nil` by prošla i procedura, která uvolní `p` dvakrát, protože ji
nikdy nejde zavolat. Tyto rozpory jsou proto chyby:

- `requires` a `borrows`, které nemohou platit zároveň, například `list(p, a) and owns p from a`, kde by `p` mělo dva
  vlastníky.
- `ensures` u `trusted proc`, které nemohou platit zároveň. Prošlo by vše, co následuje za jejím voláním.
- `ensures` u `trusted proc` nebo knihovní procedury, které jsou v rozporu s tím, co je v místě volání známé, pokud
  k tomu dojde na všech cestách. Na některých cestách to nevadí: `ensures p != nil` je dobrý kontrakt procedury, která
  pro `p == nil` ukončí program.
- Predikát, který nikde nekončí, například `owns n from a and ring(n.next, a)`. Potřeboval by nekonečnou paměť, chybí
  v něm `n == nil or`. Kruhový seznam zatím predikátem popsat nejde.

Ověřovač hledá jeden případ, který rozporný není, a rozbalí v něm nejvýš 16 predikátů. Když nenajde ani takový případ, ani
rozpor, vypíše to jako `Unproved`.

Invarianty se takto nekontrolují, protože se dokazují před cyklem. Totéž platí pro `ensures` ověřené procedury: když jsou
rozporné, procedura se opravdu nikdy nevrátí.

## Adresy proměnných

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

Lokální proměnná, jejíž adresa se někde použije, je blok vlastněný od deklarace do konce svého bloku kódu. Nemá žádný
alokátor, takže ji převezme jen `owns list` bez `from` a nikdo ji nemůže uvolnit.

- Když blok kódu skončí, třeba i přes `return` nebo `break`, musí být proměnná vlastněná. Kdyby `push` mělo jen
  `requires`, byl by konec `two_values` chyba. Příkazy odložené ve stejném bloku se provedou ještě předtím.
- Ukazatele na proměnnou potom nejde použít. Uložit je jde do vlastněné paměti, ale ne do paměti, která je `in a`, ani do
  globální proměnné.
- `&list` jde předat jako [živý parametr](#živé-parametry) bez jakéhokoliv kontraktu. Pak přes něj jde ukládat jen čísla.
- Stejně jde používat i výsledky, `push(&result, 1, a)` a pak `return` je v pořádku.

Totéž platí pro paměť literálu: `list := &List{}` deklaruje i proměnnou beze jména, která skončí s blokem, ve kterém příkaz
je. V cyklu používá každá iterace stejnou paměť, takže si adresu nejde nechat na další. Literál v podmínce, například
`if sum(&List{}) == 0`, nebo ve volání žije do konce toho příkazu.

`owns p` jde použít pro paměť z libovolného alokátoru, takže `push` může dostat i `List` vytvořený pomocí `new`. Volající
zná jeho alokátor znovu, jakmile se vlastnictví vrátí a je jisté, že jde o stejný ukazatel. V cyklu
s `invariant owns p` se alokátor zapomene.

### Adresy polí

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

`push` potřebuje `owns list`, takže se pole na dobu volání ze `state` vyjme a vlastněný zůstane jen zbytek. Hlášení a výpis
průběhu to zapisují jako `owns state without .list`. Jakmile se vlastnictví vrátí, je `state` zase celý.

- Do té doby nejde `state` uvolnit, předat přes `owns state` ani přečíst jako celek. Ostatní pole používat jde. Kdyby `push`
  mělo jen `requires`, už by to tak zůstalo.
- `&state.list` nejde uvolnit, ani když jde o první pole a samotný `state` uvolnit jde. `owns p from a` proto pro něj nikdy
  neplatí.
- Když se `&state.list` uloží do paměti, která je `in a`, musí být `in a` celý `state`. Pokud je vlastněný, převede se.
- Pole paměti, která je `in a`, živá, vypůjčená nebo v globální proměnné, je paměť stejného druhu.
- `&state.list` se počítá jako přístup do `state`, i když program jen spočítá adresu. `state` tam proto musí být živý a nesmí
  být `nil`.

V tvrzení `&` být nemůže. Cyklus, který volá `push(&state.list, 1, a)`, může mít invariant
`owns state and nodes(state.list.first, a)`. Invariant, který vlastní jen pole, potřebuje proměnnou: `list := &state.list`
a `invariant owns list`. Zbytek `state` pak cyklus používat nemůže, ledaže je `state` lokální proměnná.

## Řezy a řetězce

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

`make` vrátí `nil`, nebo celý vlastněný řez. `delete` uvolní jen celý řez, `nil` neudělá nic. Totéž platí pro řetězce, které
vrátí například `strings.clone`.

- `xs[i]`, `&xs[i]` a `xs[i:j]` jsou součástí `xs`. Jsou živé, dokud je živý `xs`: když se `xs` uvolní, nejde je použít,
  a když je `xs` `in a` nebo živý parametr, jsou i ony. Nejde je uvolnit, ale jde je [půjčit](#půjčení-prvku-nebo-části)
  proceduře, která potřebuje `owns`.
- Když se část nebo adresa prvku uloží do paměti, která je `in a`, musí být `in a` celý řez. Pokud je vlastněný, převede se.
- Prázdná část nemusí být `nil`: `delete(xs[:0], a)` by uvolnil celý blok. Kontrakt procedury, jejíž výsledek má jít předat
  `delete`, proto musí říkat `owns return from a`. Prázdná část ho nesplňuje, `nil` ano, protože není co uvolnit.
- Za `xs[i]` ověřovač předpokládá, že `i` je v mezích, protože program by jinak skončil. Index, který je mimo meze vždy, je
  chyba. Pro `#no_bounds_check` platí [jiná pravidla](#meze-bez-kontroly).
- `xs[i:j]` paměť nečte, takže `xs` tam živý být nemusí.
- `p[i]`, `p[i:j]` a `len(p)` pro `p: ^[]T` nebo `p: ^string` znamenají `p^[i]`, `p^[i:j]` a `len(p^)`. Čtou řez přes `p`,
  takže živý musí být i `p` a nesmí být `nil`. Ani `p[:]` není adresa: když se `p^` potom změní, část zůstane, jaká byla.
- V `p.xs[find(p)]` a `p.xs[find(p):]` může program číst `p.xs` znovu až po volání. Kdyby ho volání změnilo, použil by
  starý ukazatel s novou délkou, nebo nový řez. Je to proto chyba, pokud není jisté, že se `p.xs` nezměnil. U paměti, která
  je `in a`, to jisté není nikdy, takže index musí být předem v proměnné: `i := find(p)`.
- `for &x in xs` je totéž jako použití `&xs[i]`: `x` je živé, dokud je živý `xs`.
- Porovnání dvou řetězců, i pomocí `switch`, oba čte, takže musí být živé. Porovnání s `""` nečte nic.
- `copy(to, from)` přečte prvky `from` a uloží je do `to`, takže živé musí být oba, pokud není některý prázdný. Když prvky
  obsahují ukazatele, platí totéž, jako kdyby se přiřazovaly po jednom.
- `string(bytes)` není kopie, je to stejná paměť jako `bytes`: uvolnit jde jen jedno z nich a `string(bytes[:n])` je část, kterou
  uvolnit nejde. I v `string(p.xs)[find(p):]` může program číst `p.xs` znovu.

Procedura, která vrací jen část svého bloku, nemůže slíbit `owns`, protože výsledek nejde předat `delete`. Může ale blok
převést do arény a volající pak smí výsledek používat, dokud se aréna neresetuje:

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

### Meze bez kontroly

S `#no_bounds_check` program meze nekontroluje, takže u `xs[i]` a `xs[i:j]` musí být dokázané, že jsou v mezích:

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

- Direktiva může být u procedury, bloku i jiného příkazu, `#bounds_check` uvnitř kontrolu zase zapne. Ověřovač se řídí
  stejnými pravidly jako překladač, viz [co může překvapit](odin.md#no_bounds_check).
- Vyloučit se musí i záporný index, kromě typů bez znaménka. Index typu `u8` je v mezích `[256]T` vždy.
- `assert(c)` slibuje, že po něm platí `c`, protože program by jinak skončil. Totéž platí pro `ensure`, `assert_contextless`
  a `ensure_contextless`. Po `runtime.bounds_check_error_loc(loc, i, n)` se ví, že `0 <= i and i < n`.
- `assert`, který selže vždy, je chyba, kromě `assert(false)`, který říká, že se sem program nedostane. Ověřovač nekontroluje,
  jestli je to pravda.
- Operace s dynamickými poli, například `pop` a `ordered_remove`, meze kontrolují i s `#no_bounds_check`.

### Ukazatele v prvcích

Hodnoty prvků si ověřovač nepamatuje. O ukazatelích v nich ví jen to, kde mohou být:

- V řezu, který je `in a`, živý nebo vypůjčený, jsou ukazatele stejného druhu a platí pro ně stejná pravidla jako
  pro pole struktur.
- V řezu z `make` jsou nejdřív všechny `nil` a ověřovač si pamatuje, co se do nich uložilo. Řez tedy jde předat jako
  [živý parametr](#živé-parametry) nebo převést na `in a`, když totéž platí pro vše, co se do něj uložilo.
- V řezu z `owns` v kontraktu nebo invariantu se ví jen to, co říká [`each`](#tvrzení-o-prvcích). Bez něj je jde přečíst,
  ale ne použít.

Ukazatel na vlastněný blok, který se do řezu uložil, jde po přečtení zase použít, jen když některý kontrakt nebo invariant
procedury, nebo kontrakt něčeho, co volá, mluví o [vlastnictví takových prvků](#vlastněné-prvky). V aréně nic z toho nevadí,
stačí invariant `parts in a`:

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

### Tvrzení o prvcích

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

Volající vlastní řez, ale ne řetězce v něm: to jsou části `s`. Smí je proto používat, dokud je živý `s`, a to i po
`delete(words, a)`. Bez `each` by o nich nevěděl nic a nesměl by je číst.

- Do `each` patří jen jedno tvrzení. V `each x in xs: live x and owns p` je `owns p` už mimo, víc tvrzení o prvku musí být
  v závorce.
- U struktur jde mluvit o jejich polích: `each n in nodes: (n.name via s and n.next in a)`. O polích, která tvrzení
  nezmiňuje, se neví nic. Paměť, na kterou prvek ukazuje, číst nejde, takže `live n.next.name` je chyba.
- Řez musí to samé tvrzení předtím vlastnit přes `owns xs`. U živého řezu nebo řezu, který je `in a`, totéž platí pro prvky
  samo. Pole pevné délky stačí, aby šlo přečíst: `each x in names: x in a`. `each x in names: live x` je totéž co `live names`.
- Každá část uvnitř musí mluvit o prvku. `each x in xs: live s` je chyba, protože by to u pole bez prvků platilo vždy.
- V `requires` a `borrows` se místo `x via s` píše `live x`, stejně jako [`live p^`](#živé-hodnoty-za-vlastněným-ukazatelem).
  Volaný smí prvky přesouvat, ale ne uvolnit paměť, na kterou ukazují:

```
swap :: proc(xs: []string, i, j: int) {
	xs[i], xs[j] = xs[j], xs[i]
}
```

```
proc swap:
    borrows owns xs and each x in xs: live x
```

- Po `each x in xs: x in a` jsou v aréně jen prvky, řez ne. Vlastněné bloky, které jsou v řezu uložené, se do ní tím převedou.
- `each` smí být i v predikátu nebo v jiném `each`, viz [níže](#each-v-predikátech).

### Vlastněné prvky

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
		if count := append(&nodes, n); count == 0 { // alokace selhala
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

`each n in nodes: owns n from a` znamená, že každý prvek vlastní svůj blok, takže jsou všechny různé. Uvnitř smí být i `or`,
`==>`, porovnání a predikáty: `each e in entries: (owns e.key from a and (e.is_used ==> owns e.node from a))`. Samotný řez
nebo pole musí dál vlastnit předchozí `owns`.

- **Část:** `each n in nodes[i:j]` mluví jen o části. Mez smí být totéž co v [porovnání čísel](#čísla).
  Musí platit `0 <= i <= j <= len(nodes)`.
- **Prvky v kódu:** když kód prvek použije, ověřovač ho vyjme sám. Když je pak potřeba celek, musí být každý prvek buď nedotčený,
  nebo jeho současnou hodnotu musí něco vlastnit. Po `free(nodes[i], a)` tedy něco chybí, dokud se tam neuloží nový uzel nebo se
  prvek neodebere.
- **Cykly:** invariant smí použít `i` z `for n, i in nodes` a `for i in 0 ..< len(nodes)`, znamená index, který je na řadě. Když
  ho kód nepojmenuje, je to `index(n)`. Když cyklus prošel všechny prvky, je `index(n)` za ním rovno `len(nodes)`, takže
  v `nodes[index(n):]` nic nezbylo.
- **Bez `each`:** volání nebo cyklus, které mají jen `owns nodes`, smí prvky přepsat, takže se jejich vlastnictví ztratí. Chyba to
  je, až když je něco potom použije.
- **Čtení:** pole vlastněných prvků jde předat jako [živý parametr](#živé-parametry) a cyklus ho může projít s invariantem
  `nodes via nodes`. `each` pak musí říct o všech ukazatelích v paměti prvků, že jsou živé, stejně jako predikát. Také nesmí
  záviset na číslech a `bool` v prvcích, protože ty smí volaný měnit.
- Volaný může potřebovat méně, než co se ví: `each n in nodes: (n == nil or owns n from a)` jde splnit polem, kde se vlastní
  všechny uzly. Po `borrows` volající ví jen to, co je tam napsané, takže bez `from a` by uzly už nemohl uvolnit.
- `via` a `live` o stejných prvcích musí být v samostatném `each` o všech z nich, například
  `each e in entries: owns e.node from a and each e in entries: e.name via s`.
- `copy(nodes, others)` a `append(&nodes, ..others)` vlastnictví nepřesouvají, zůstává u původních ukazatelů.

Po nepovedené alokaci se uvolní jen prvky, které už vznikly:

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

Aby se vědělo, které prvky zbývají, potřebuje ověřovač přesné indexy. Kdy zná výsledek `i + 1`, popisuje část [Čísla](#čísla).

### Půjčení prvku nebo části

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

`push` a predikát `nodes` jsou z [adres proměnných](#adresy-proměnných). Když volaný potřebuje `owns list` nebo `owns names`, prvek
nebo část se na dobu volání z pole vyjme, stejně jako [pole struktury](#adresy-polí). Spolu s ní se předá i to, co o těchto prvcích
říká `each`. Hlášení a výpis průběhu to zapisují jako `owns names without [0:end]`. Jakmile se vlastnictví vrátí, je pole zase celé.

- Dokud se nevrátí, jde používat jen ostatní prvky. Musí být jisté, že jsou to jiné prvky: `swap(&xs[i], &xs[j])`, kde volaný
  potřebuje obojí vlastnit, projde, jen když se ví, že `i != j`, například uvnitř `if i != j`. Totéž platí pro části, `xs[:i]`
  a `xs[i:]` se nepřekrývají.
- Kdyby `push` mělo jen `requires`, chyběl by prvek dál. Pole by pak nešlo uvolnit ani předat jako celek.
- Prvek ani část nejde uvolnit. `owns xs from a` pro ně proto nikdy neplatí, procedura, která je má dostat, musí mít `owns xs`
  bez `from`. Takový řez může být prázdný, i když není `nil`.
- O prvcích části se po volání ví jen to, co říká `ensures` nebo `borrows`, o ostatních vše jako předtím.
- Funguje to i pro `push(&x, 1, a)` v `for &x in xs`, pro pole prvku `&xs[i].list` a pro `xs[:]` u dynamického pole nebo pole
  pevné délky. Prvky řezu, který je `in a` nebo živý, takto předat nejde, protože je procedura nevlastní.

### `each` v predikátech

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

Všichni potomci jsou různí a každý z nich je celý strom. Predikát, který používá sám sebe uvnitř `each` o řezu nebo dynamickém
poli, už před tím žádné jiné `owns` nepotřebuje: když existuje prvek, vlastní se i paměť pole. U pole pevné délky musí
předcházet `owns` nějakého ukazatele, stejně jako mimo `each`.

Typy parametrů se píšou stejně jako v Odinu, například `[]^Node`, `[dynamic]^Node` nebo `[4]^Node`.

`each` smí být i přímo v jiném `each`:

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

Totéž může říct predikát, což je kratší, když je to potřeba na více místech:

```
predicate nodes(row: []^Node, a: Allocator):
    owns row from a and each n in row: owns n from a

proc destroy_rows:
    requires owns rows from a and each row in rows: nodes(row, a)
```

Oba zápisy znamenají totéž, takže pole popsané jedním z nich jde předat proceduře, která používá druhý. Ve vnitřním `each` musí
každé tvrzení mluvit o jeho vlastním prvku, `each row in rows: each n in row: owns row` je chyba.

### Převod prvků do arény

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

Do arény se převede celý strom najednou a nic z něj už nejde uvolnit samostatně. Ověřovač z definice `tree` pozná, že vše
dosažitelné z `t` je z `a`. Stejně to funguje pro seznam a pro pole, jehož prvky popisuje `each`. Definice proto musí mluvit
o všech ukazatelích: u uzlu se jménem samotné `owns n from a` nestačí, musí tam být i `n.name in a`.

Dynamické pole, ze kterého se něco odebralo přes `pop`, `clear` nebo `ordered_remove`, s vlastněnými prvky převést nejde, protože
jeho starší kopie může pořád obsahovat ukazatele, které jsou teď za koncem.

### Pole pevné délky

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

Pole `[4]T` je součástí proměnné, struktury nebo bloku, ve kterém leží, a platí pro něj totéž co pro prvky a části řezů:

- `xs[i]`, `&xs[i]` a `xs[:]` jsou živé, dokud je živý ten celek. Nejde je uvolnit ani předat přes `owns … from`, ani kdyby šlo
  o stejný ukazatel, jaký vrátilo `new`.
- `p[:]` pro `p: ^[4]T` se počítá jako přístup do `p`, stejně jako adresa pole struktury, takže `p` nesmí být `nil`.
- Když se z lokálního pole vytvoří řez, používá se tím jeho adresa, takže je to
  [proměnná v paměti](#adresy-proměnných): po zániku proměnné už část použít nejde.
- Ověřovač si pamatuje jen to, které ukazatele se do pole uložily, ne na který index, pokud některý kontrakt nebo invariant
  nemluví o [vlastnictví prvků](#vlastněné-prvky) takového pole. Pole deklarované bez hodnoty nebo
  vytvořené přes `new` obsahuje `nil`. Po `owns` se o [ukazatelích v prvcích](#ukazatele-v-prvcích) neví nic.
- Statická data, například řetězcové literály, jde ukládat i v cyklu. Když cyklus ukládá jiné ukazatele, ví se za ním
  o prvcích jen to, co říkají invarianty, například `names via s` nebo `each x in names: x in a`.
- `for x in xs` pole nekopíruje. Každá iterace čte prvek z původní paměti, takže musí zůstat živá a změny z předchozích
  iterací jsou vidět.

Pole v parametru smí obsahovat jen ukazatele, které volající drží [živé](#živé-parametry), nebo ty, o kterých kontrakt něco
říká v `each`, například `each x in xs: x in a` nebo `each x in xs: owns x from a`.

Prvky jde vlastnit stejně jako u řezů:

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

- Pole samotné se nevlastní. Stačí, aby šlo přečíst, takže smí být i v parametru, ve výsledku nebo v lokální proměnné:
  `ensures each n in return: (n == nil or owns n from a)`.
- Po `other := nodes` obsahují obě pole stejné ukazatele a vlastnictví je jen jednou. Uvolnit prvek jde přes kterékoliv z nich.
  Když se prvek jednoho z nich změní, vlastnictví ostatních zůstane u něj a o prvcích druhého pole se neví nic.
- Stejný prvek musí mít dokazatelně stejný index. Dva výsledky `uint(n.value) % 64` jsou pro ověřovač různé, index je proto potřeba
  uložit do proměnné jako v `insert`.

## Dynamická pole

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

`owns xs from a` znamená, že `xs` používá alokátor `a` a celý jeho blok nevlastní nikdo jiný. Dovoluje pole zvětšit i uvolnit
pomocí `delete(xs)`. Pole smí být prázdné, i bez jakéhokoliv bloku. Pro `xs: ^[dynamic]int` je `owns xs` vlastnictví proměnné a
`owns xs^` vlastnictví prvků, `append` potřebuje obojí.

`owns xs` bez `from` říká totéž, jen není znám alokátor. Protože si ho pole pamatuje samo, jde zvětšit i uvolnit, ale po
`free_all` kterékoliv arény se ztratí.

V `borrows` a v invariantech `owns xs` bez `from` navíc slibuje, že pole má na konci stejný alokátor jako na začátku, nebo
`context.allocator`, když na začátku žádný nemělo. `push` z příkladu by proto parametr `a` nepotřebovala, stačilo by
`borrows owns xs and owns xs^` a volající by dál věděl, že pole je z `a`. Procedura, která pole nahradí jiným s jiným
alokátorem, musí mít zvlášť `requires` a `ensures`, cyklus invariant s `from`. V predikátu `owns xs` bez `from` o alokátoru
neslibuje nic.

Pole si při zvětšení může pořídit nový blok a starý uvolnit. Jestli se to stane, záleží na volné kapacitě, a tu ověřovač
nesleduje. Po každém `append`, `append_nothing`, `inject_at`, `assign_at`, `reserve`, `resize` a `shrink` proto nejde použít nic,
co ukazovalo do starého bloku: `&xs[i]`, `xs[i:j]` ani kopie `xs`.

```
bad_append :: proc(a: Allocator) {
	xs := make([dynamic]int, 3, a)
	first, old := &xs[0], xs
	append(&xs, 1)
	first^ = 1 // chyba
	old[0] = 1 // chyba
}
```

- `pop`, `pop_front`, `ordered_remove`, `unordered_remove`, `remove_range` a `clear` blok nechají, takže ukazatele i kopie po
  nich zůstanou živé. Stačí jim, že je pole živé. Kromě `pop` a `clear` přesouvají prvky: ukazatel pak míří na jiný prvek,
  a když prvky obsahují ukazatele, končí [výpůjčky](#vrácení-ukazatele-ze-živého-parametru) z pole stejně jako po
  `xs[0] = xs[1]`.
- `inject_at` a `assign_at` nesmí dostat část téhož pole, například `inject_at(&xs, 0, ..xs[:])`. Mohou totiž starý blok uvolnit
  dřív, než ji přečtou, viz [zvláštnosti Odinu](odin.md#dynamická-pole). `append(&xs, ..xs[:])` je v pořádku.
- Literál `[dynamic]T{x, y}` je pole z `context.allocator`, ve kterém jsou `x` a `y`, nebo prázdné, když alokace selže.
- `xs[:]` je jen část jako u řezů: uvolnit ani zvětšit ji nejde, ale jde ji [půjčit](#půjčení-prvku-nebo-části).
- Pole, které je `in a`, jde číst, přepisovat mu prvky a zkracovat ho, ale ne zvětšit ani použít `shrink`. Jiné ukazatele do
  starého bloku by ověřovač nenašel, a když `a` není aréna, `append` starý blok uvolní. Pole pro strukturu v aréně je proto potřeba nejdřív celé
  vytvořit v proměnné s `owns xs from a` a pak ho do struktury uložit, tím se převede na `in a`.
- Pro [ukazatele v prvcích](#ukazatele-v-prvcích), [`each`](#tvrzení-o-prvcích) a [vlastněné prvky](#vlastněné-prvky) platí
  totéž co u řezů. Zvětšení zachová, co se o prvcích ví, a `append` přidá uložené hodnoty. Když alokace selže, pole zůstane,
  jaké bylo, a vlastněné `x` z `append(&xs, x)` v něm není. Že ho pak nikdo neuvolní, ověřovač nehlásí.
- Cyklus, který pole zvětšuje, potřebuje invariant jako `owns xs from a`. V `for x in xs` být `append` smí,
  ale cyklus projde i přidané prvky, viz [zvláštnosti Odinu](odin.md#změna-procházeného-pole).
- `append(xs, x)` pro `xs == nil` neudělá nic, `pop(&xs)` na prázdném poli program ukončí,
  stejně jako `ordered_remove(&xs, i)` s `i` mimo meze.

### Pole bez alokátoru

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

Pole deklarované bez hodnoty alokátor nemá. Vezme si `context.allocator`, až když se poprvé zvětší. `owns xs from a` pro něj
proto platí, jen když je `a` ten samý alokátor jako `context.allocator`. Pro jiný alokátor je potřeba `make([dynamic]int, a)`,
které nic nealokuje, jen ho nastaví.

Když procedura dostane `owns xs from context.allocator`, neví, jestli pole alokátor už má. Pokud mezitím `context.allocator`
změní, je `append` chyba, protože by mohl alokovat z nového. V predikátu znamená `context.allocator` ten, který platil, když
predikát vznikl.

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

`strings.Builder` je struktura s dynamickým polem `buf`, takže pro ni platí totéž. Procedury `strings.write_*` mají kontrakt
`borrows owns b and owns b.buf` a stejný potřebuje i každá vlastní, která builder dostane a zapisuje do něj.

- Výsledek `strings.to_string(b)` je vypůjčený z `b.buf`: po dalším zápisu, `strings.builder_reset` nebo
  `strings.builder_destroy` ho použít nejde. `strings.write_string(&b, strings.to_string(b))` se proto odmítne také.
- Zápis alokátor nemění, takže po `b := strings.builder_make(a)` platí i po zápisech `owns b.buf from a`.
- Bez kopie jde text vrátit pomocí `return strings.to_string(b)` a `ensures return in a`. Builder se tím převede do arény.
  `ensures owns return from a` neplatí, protože text je jen [část](#řezy-a-řetězce) bloku.
- `strings.builder_make(10, a)` může selhat a vrátit builder bez alokátoru. `owns b.buf from a` proto platí, jen když se
  zkontrolovala chyba. `strings.builder_make(a)` nealokuje nic, takže selhat nemůže.

## Globální proměnné

Globální proměnnou může změnit kterákoliv procedura, takže si ověřovač její hodnotu nepamatuje. Kontrolovat je potřeba
lokální kopii: `if n := first; n != nil`.

Cyklus může procházet `names` bez kopie, když do té proměnné ani do jejích polí nic v balíčku nepřiřazuje a nic nepoužívá
její adresu. Počítají se všechny procedury, i ty, které nejsou dokázané.

Globální proměnné a paměť, která je z nich dosažitelná, smí obsahovat jen ukazatele na paměť, která se nikdy neuvolní:
řetězcové literály, jiné globální proměnné a `nil`. Uložit cokoliv jiného je chyba, i kdyby šlo o paměť z arény, která se
nikdy neresetuje. Ukazatele z globálních proměnných proto jde použít vždy a kontrakty o nich nemluví.

`&config` jde předat jako [živý parametr](#živé-parametry), ale nikdo ho nemůže vlastnit. Ukazatele přečtené
z globálních proměnných nejde uložit do paměti, která je `in a`, s výjimkou řetězců.

## Cykly

Cyklus se označí labelem, nebo pořadím v proceduře od 1. Vnořené procedury se počítají zvlášť. Invariant platí před
každým vyhodnocením podmínky. Smí používat lokální proměnné, které jsou tam vidět, ale ne hodnoty prvků z `for x in xs`,
jen jejich [indexy](#vlastněné-prvky).

Podmínka a tělo cyklu smí používat jen paměť, kterou vlastní invarianty, nebo kterou si
[vypůjčí](#vlastněná-paměť-v-cyklu). Ostatní vlastnictví se vrátí až za cyklem.

Ukazatele, které jsou `in a`, jde v cyklu používat i bez invariantu, pokud invarianty nevlastní `arena(a)`. Jinak může
některá iterace arénu resetovat, takže z ní zůstane živé jen to, co invarianty zmiňují. Bez `arena(a)` v invariantech
smí cyklus z `a` jen alokovat.

`for x in xs` čte prvky v každé iteraci, takže paměť `xs` musí být živá před každou z nich. Odin si pamatuje délku `xs`,
ale ukazatel čte před každou iterací znovu. Kdyby cyklus `xs` změnil, četl by nový řez až do staré délky, třeba i za
jeho koncem. Přiřadit v cyklu do proměnné `xs` je proto chyba. Když se řez čte přes ukazatel jako v `for x in p.xs`,
nebo když se používá adresa `xs`, musí být na konci každé iterace s voláním nebo přiřazením přes ukazatel v `p.xs` tentýž
řez. Pokud je `p` vlastněné, musí ho proto vlastnit i invariant. U paměti, která je `in a`, a u globálních proměnných,
které něco v balíčku mění, to dokázat nejde a je potřeba procházet kopii: `xs := p.xs`. Část jako v `for x in p.xs[1:]`
kopie je, `p.xs[:]` ani `p.xs[0:]` ne a s nimi nesmí být v cyklu žádné volání ani přiřazení přes ukazatel.
[Dynamických polí](#dynamická-pole) se to netýká.
Přehled, co se kdy čte, je ve [zvláštnostech Odinu](odin.md#změna-procházeného-pole).

[Proměnné, jejichž adresa se používá](#adresy-proměnných), jde v cyklu používat i bez invariantu, pokud je invarianty
nevlastní. Každá iterace musí jejich vlastnictví zachovat. Když cyklus mění ukazatele v takové proměnné, musí invarianty
říct, co se o nich ví, například `invariant nodes(list.first, a)`. Jinak by se ta paměť ztratila.

`for x in next(&it)` volá proceduru před každou iterací, viz [iterátory](#iterátory).

### Živé parametry v cyklu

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

O proměnné, do které cyklus přiřazuje, ví ověřovač jen to, co říkají invarianty. `live n` říká, že `n` patří do stejné
paměti jako [živé parametry](#živé-parametry): je to `nil`, prázdný řetězec, neměnná statická data, nebo ukazuje do
paměti, kterou volající drží živou po celé volání. Pro proměnné, které se v cyklu nemění, invariant potřeba není.

`live n` je vlastně `n in x`, kde `x` je aréna volajícího, která nemá jméno a během volání se neresetuje. Ukazatele
přečtené z této paměti jsou také `live`. Na rozdíl od `in a` tam nejde uložit žádný ukazatel, ani když je `live`.

O vlastněném bloku ani o paměti, která je `in a`, `live n` neplatí. Procedura je totiž může uvolnit pomocí
`free` nebo `free_all`. Pro ně slouží invarianty s `owns`, predikátem, `in` nebo `via`.

### Vlastněná paměť v cyklu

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

S invariantem `list(n, a)` by cyklus uzly, které už prošel, ztratil, a `list_destroy` by nešlo zavolat. `n via first`
nic nevlastní, jen si paměť dosažitelnou z `first` po dobu cyklu vypůjčí. Za cyklem je `list(first, a)` stále vlastněný.

`n` se chová jako [vypůjčený ukazatel](#vrácení-ukazatele-ze-živého-parametru), který vrátila procedura: jde přes něj číst
a ukládat čísla, ale ne ukazatele, a nejde ho uvolnit. Použít ho jde i za cyklem, dokud se s vypůjčenou pamětí nic
nestane. V cyklu jde stejně používat i samotný `first`.

- Vpravo od `via` může být parametr, výsledek, lokální proměnná, nebo jejich pole. Nesmí se číst přes ukazatel: pro
  `list: ^List` se místo `n via list.first` píše `n via list`. Výjimkou je `old` s hodnotami, které jsou
  [živé podle kontraktu](#živé-hodnoty-za-vlastněným-ukazatelem).
- Cyklus proměnnou vpravo od `via` nesmí měnit, u `n via n` s `n = n.next` by se nevědělo, kam `n` ukazovalo na začátku.
  Slouží k tomu jiná proměnná, nebo `param(n)`, když je `n` i parametr.
- `first via first` neříká o hodnotě `first` nic nového, ale dovolí cyklu paměť dosažitelnou z `first` používat.
- Vše, co je z `first` dosažitelné, musí být před cyklem živé. Predikát proto musí mluvit o všech ukazatelích ve své
  paměti, stejně jako když se `first` předává jako [živý parametr](#živé-parametry).
- Invarianty nesmí tutéž paměť zároveň vlastnit, takže `list(first, a) and n via first` je chyba. Totéž platí pro
  `arena(a)`, když je z `a` něco, co je z `first` dosažitelné.
- Když platí `first in a`, je i `n` v cyklu `in a`, takže přes něj jde ukládat ukazatele `in a`.

Vnořený cyklus si může vypůjčit jen to, co smí používat tělo vnějšího cyklu. Když vnější cyklus prochází seznam pomocí
`n via first`, stačí ve vnitřním `m via first` nebo `m via n`. Když vnější cyklus seznam neprochází,
potřebuje invariant `first via first`.

### Iterátory

Cyklus může procházet výsledky procedury, jejíž poslední výsledek je `bool`. Když `next_char` vrací i `ok`, jde
`count_chars` z části [výše](#živé-hodnoty-za-vlastněným-ukazatelem) napsat takto:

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

Je to totéž co `for` bez podmínky, který začíná `c, ok := next_char(&rest)` a `if !ok { break }`:

- Celé volání včetně argumentů se vyhodnotí před každou iterací, až po invariantech. Smí proto používat jen stejnou paměť
  jako tělo.
- Proměnné cyklu jsou kopie výsledků kromě posledního. Ví se o nich jen to, co říká `ensures`, a invarianty je zmiňovat
  nemohou.
- Když volání vrátí `false`, cyklus skončí a ostatní výsledky se ztratí. Kdyby byl některý z nich vlastněný blok, už ho
  nikdo neuvolní.

Iterace může vlastnictví převzít a paměť uvolnit:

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

`for x in f()`, kde `f` vrací řez a `bool`, prochází výsledky volání, ne prvky řezu. Platí to i s `#optional_ok`. Když je
poslední výsledek chyba a `f` má `#optional_allocator_error`, zavolá se `f` jen jednou a cyklus prochází prvky.

## Gramatika

Odsazení a konce řádků nemají význam, `//` začíná komentář. Klíčová slova se poznají podle pozice, takže proměnná se smí
jmenovat `from`, `arena` nebo `old`. Predikát se nesmí jmenovat `arena`, `param`, `return`, `old`, `index` ani `len`.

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
