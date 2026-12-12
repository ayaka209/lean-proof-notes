# Extending mathematical notation

The same renderer formats formulas in the statement, proof, and references. It parses formulas extracted from Lean into expression trees and renders them as LaTeX. The compiler reports remaining Lean notation on standard error. Add `--strict-notation` to make those diagnostics fail compilation before the manuscript is written.

## Change an existing notation

Start with [the notation table](../tools/notation.py). Entries apply across theorems.

| To add | Edit | Example |
| --- | --- | --- |
| A set or constant | `SETS` | `Nat` → $\mathbb N$ |
| A familiar structure or a combination of structures | `STRUCTURES`, `STRUCTURE_BUNDLES` | `CommRing` → commutative ring |
| A structural property or distinguished element | `STRUCTURE_PROPERTIES`, `STRUCTURE_ELEMENTS` | Order-preserving addition and distinguished zero |
| A function or predicate | `FUNCTIONS` | `Int.gcd` → $\gcd(a,b)$ |
| A special function layout | `FUNCTION_LAYOUT` | `Nat.choose` → $\binom{n}{k}$ |
| An operator | `INFIX`, `PREFIX`, or `POSTFIX` | Remainder, cardinality, factorial |
| Delimiters or indexed operators | `DELIMITERS` or `BIG_OPERATORS` | Absolute value, floor, finite sums |
| Paired endpoint syntax | `ENDPOINT_DELIMITERS` | An unordered interval uses the minimum and maximum as endpoints |
| Modular congruence suffix | `MODULAR_MARKERS` | Natural and integer congruence share the usual modulus notation |

In `FUNCTIONS`, specify the argument count and LaTeX command. The default layout is $f(x)$. When the function needs a different layout, select an existing style in `FUNCTION_LAYOUT` or add one to [`math_expr`](../tools/math_layout.py).

Higher precedence numbers bind more tightly. Use `RIGHT_ASSOCIATIVE` for operators such as exponentiation and `SYNTAX_TOKENS` for multi-character tokens such as `⁻¹`.

## Add a grammar rule

For syntax with its own grouping or scope, add an expression node in [`proof_expr.py`](../tools/proof_expr.py) and render that node in [`math_layout.py`](../tools/math_layout.py). For example, `∑ k ∈ s, m ^ k < m ^ n` parses as a comparison whose left side is a sum. It renders as $\sum_{k\in s}m^k<m^n$. Keep that distinction when choosing precedence and parentheses.

Use standard mathematical forms where they fit the declaration. Set comprehensions use $\{x\mid P(x)\}$, casts retain an explicit embedding $\iota(x)$, and pattern matching becomes a piecewise expression. Use a structure bundle only for a conventional description of the full combination of assumptions. Preserve the propositions attached to hidden proof arguments. When no standard notation fits, the renderer assigns a local symbol and uses checked definitions, characterizations, or laws when available. A cited library result keeps its number throughout a manuscript and is listed where it first appears. [Declaration mapping](../tools/mathlib_labels.py)

## Generate descriptions from Mathlib documentation

Add `--structure-docs` when compiling a Lean source file to try generated descriptions of ordered structures. This loads the documentation layer of the imported modules. The saved IR records declaration documentation, direct parents, structure fields, and the source binder of each class requirement when it is a local instance or an inherited projection. Compiling that IR again uses the saved metadata offline.

The renderer recognizes definitions whose documentation identifies an order and whose checked hierarchy supplies a binary relation. For a documented compatibility class, it can combine the algebra and order descriptions when both requirements trace to the stated instances on the same carrier. The generated wording retains the compatibility clause from the documentation. For a proposition-valued structure with one proof field and no parent structures, the extractor can instantiate and retain the field's law. This also works through aliases. The existing notation table supplies other descriptions.

## Recover symbols from checked notation

The same `--structure-docs` mode can recover a symbol for a structure with one data field. The extractor looks for notation in the checked theorem statement, including its binder types. It checks that the expression reduces to the field on the actual local instance, then rebuilds it with fresh operands and checks the same projection again. The IR records the projection, printable template, operand types, observed expression, and the permutation between the template operands and the projection arguments.

A new domain can supply a regular Lean notation declaration and use the notation in a checked statement. The compiler can display a checked symbolic atom, unary operation, or binary operation or relation through this route. For a named operation, it also accepts a name documented by Mathlib when the checked printable template supplies the corresponding operands. New symbolic tokens can render at recorded occurrences even when the general expression grammar does not know their precedence. Other shapes need an expression layout, and proof-only occurrences need a checked observation.

## Recover function coercions and instance parameters

The extractor records Lean's registered function coercions. When a cast of a constructor value is definitionally equal to one of its checked fields, it prints that field. A remaining function coercion can be printed as an underlying map when the inventory identifies its registration and the local instance is unambiguous. A constructor cast without a checked field and an ambiguous registration still raise strict diagnostics.

The renderer leaves bracketed instance parameters implicit when a checked declaration identifies the slots and each name resolves to a unique local class parameter. The proof display also recognizes aliases of the leading declaration binders. Implicit parameters of generated projection declarations can carry a class type even when Lean gives them an ordinary binder. The saved IR records the class type evidence, so re-extract a source file to populate it.

## Introduce families of maps

The extractor records a family when the actual instance consists of a registered function coercion and a checked injectivity field for that same operation. It records the carrier, domain and codomain. A checked field or class argument can link a property to that same family. If the declaration documentation names the mathematical role, the statement uses that description and the proof reuses the carrier symbol. An undocumented property keeps its checked law or a defined local symbol, and the family introduction gives the verified function signature.

A proof that uses a structural law can explain its source at the point of use. The extractor locates the actual projection and instance in the checked term, including simple forwarding lemmas. The proof follows the chosen instance arguments back to the assumption that supplies the law. The evidence keeps the intermediate occurrences, while the manuscript presents the relevant assumption and the applied law. The theorem still states its structural assumptions, including the meaning of any structure named by a notation symbol.

## Read operators from Lean

The IR records the declaration, fixed notation tokens, and operand ranges for symbolic applications that Lean's pretty printer tags. Each range is measured in characters in the recorded formula. Each operand also records its position in the checked term. Layout reads these applications before tokenizing the surrounding text, including when a printed identifier and an operator are adjacent or an application has more than two operands. Layout reuses an existing mathematical presentation or reads a documented type name. Conflicting records and checked applications without a mathematical presentation produce notation diagnostics.

The extractor checks that the underlying function determines the bundled map and compares its action on a fresh input. When this identifies an identity, a composition with a verified operand order, or the inverse supplied by a checked equivalence, the IR records the operation and its operand positions. The renderer can then use identity, composition, or inverse notation in formulas. Re-extract an older IR to populate these records.

## Extend operator layouts

The renderer preserves standard visual forms from checked notation, including a capital-letter superscript and a recognized infix glyph. It uses the saved operand boundaries to group nested expressions.

When a mathematical convention needs a choice, pass a UTF-8 JSON file with `--operator-layouts`. Keys are exact Lean declaration names. Each entry has a `style`, an `arity` for the visible operands, and a `symbol` containing one LaTeX command or literal symbol. The styles are `infix` for two operands, `superscript` for one, and `prefix` or `function` for any positive arity. Operands follow the order checked by Lean. If an entry does not match an application, layout uses its usual checked notation or a local symbol with a definition. [Example file](operator-layouts.json)

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --operator-layouts docs/operator-layouts.json --github -o proof.md
```

## Read the notation section

The notation section starts with symbols used in the statement, proof, and cited results. A checked operation can use a local function symbol with a link to its exact library declaration. When a checked defining equation is readable, the compiler displays it and includes the symbols it needs. A library structure or a helper introduced by an equation points to its original definition. The proof shows the individual structural laws it actually uses.

For a project declaration with a source location, the renderer can use a unique plain-language form of its declared name. The same notation appears in the statement and in the checked definition. Local records can also show the fields and laws returned by Lean's checked constructor. Ambiguous or unsuitable spellings fall back to manuscript-local symbols.

For a structure described by a local symbol, the notation section can introduce an observed type-changing operation by its checked signature. The compiler follows the declared class requirements and inherited fields. This can explain a coercion or a subtraction between points before the proof uses it.

## Extend type names

The compiler uses docstrings saved from the project's checked Lean declarations, including Mathlib declarations in projects that import them. The extractor recognizes opening descriptions such as “An order embedding is …” or a documented type of objects. The resulting name can appear at the first use of a type. [Naming rules](../tools/type_names.py)

Pass a UTF-8 JSON file with `--type-names` to supply plain-text labels keyed by the full Lean declaration name. Your labels take precedence over names inferred from docstrings. For example, save this as `type-names.json`.

```json
{
  "Homeomorph": "topological isomorphism",
  "AddMonoidHom": "additive monoid homomorphism"
}
```

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --type-names type-names.json --github -o proof.md
```

A missing name gives a warning on standard error with the declaration name. With `--strict-notation`, the same diagnostic stops compilation before the manuscript is written.
