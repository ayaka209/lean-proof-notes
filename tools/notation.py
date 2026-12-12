"""Mathematical vocabulary shared by the expression parser and renderer."""

# A qualified identifier may contain primes and Lean's disambiguation marks.
IDENTIFIER_PART = r"[^\W\d]\w*(?:(?:[✝†]\w*)|['′]+)*\??"
IDENTIFIER = rf"{IDENTIFIER_PART}(?:\.{IDENTIFIER_PART})*"
SYNTAX_TOKENS = ("<=>", "s.t.", ":=", "=>", "::", "//", "[X]", "[[", "-[", "×ˢ", "×'", "⁻¹", "→+*", "→₀",
                 "++", ">>>", "<<<", "&&&", "!=", "≃ₚ")
TYPE_ARROWS = {"↪": r"\hookrightarrow", "→+*": r"\xrightarrow{\mathrm{ring}}",
               "→₀": r"\xrightarrow{\mathrm{fin.\ supp.}}"}
PREFIX = {"#": "cardinality", "↑": "embedding", "⇑": "function-coercion"}
POSTFIX = {"!": "!", "‼": "!!", "⁻¹": "^{-1}"}
DELIMITERS = {"|": ("|", r"\lvert", r"\rvert"), "⌊": ("⌋", r"\lfloor", r"\rfloor"),
              "⌈": ("⌉", r"\lceil", r"\rceil"), "⟦": ("⟧", "[", "]")}
ENDPOINT_DELIMITERS = {"[[": ("unordered-interval", "]", "]")}
MODULAR_MARKERS = frozenset({"MOD", "ZMOD"})
BIG_OPERATORS = {"∑": r"\sum", "∏": r"\prod", "⨆": r"\sup", "⨅": r"\inf"}
LOGICAL = {"<=>": (-2, r"\Longleftrightarrow"), "↔": (-2, r"\Longleftrightarrow"),
           "=>": (-1, r"\Rightarrow"), "→": (-1, r"\to")}
LOGICAL.update({arrow: (-1, layout) for arrow, layout in TYPE_ARROWS.items()})
RIGHT_ASSOCIATIVE = frozenset({"∧", "∨", "^", "=>", "→", "::", "×", "×'", "∘", "▸"})

SETS = {"Nat": r"\mathbb N", "Int": r"\mathbb Z", "Rat": r"\mathbb Q", "Real": r"\mathbb R",
        "Complex": r"\mathbb C", "ℕ": r"\mathbb N", "ℤ": r"\mathbb Z", "ℚ": r"\mathbb Q",
        "ℝ": r"\mathbb R", "ℂ": r"\mathbb C", "True": r"\top", "False": r"\bot",
        "∅": r"\varnothing", "⊤": r"\top", "⊥": r"\bot", "∞": r"\infty", "Real.pi": r"\pi"}
SETS.update({"[]": r"\langle\rangle", "Nat.zero": "0", "Prop": r"\text{proposition}",
             "Type": r"\mathcal U", "Sort": r"\mathcal U", "none": r"\bot",
             "Bool": r"\mathbb B", "Bool.false": r"\mathrm{false}", "Bool.true": r"\mathrm{true}",
             "false": r"\mathrm{false}", "true": r"\mathrm{true}"})
STRUCTURES = {
    "Semigroup": "semigroup", "Monoid": "monoid", "CommMonoid": "commutative monoid",
    "Group": "group", "CommGroup": "abelian group", "AddCommGroup": "abelian additive group",
    "Semiring": "semiring", "CommSemiring": "commutative semiring", "Ring": "ring",
    "CommRing": "commutative ring", "DivisionRing": "division ring", "Field": "field",
    "IsDomain": "domain", "IsReduced": "reduced", "Nontrivial": "nontrivial",
    "Preorder": "preordered set", "PartialOrder": "partially ordered set", "LinearOrder": "linearly ordered set",
    "Lattice": "lattice", "CompleteLattice": "complete lattice",
    "Fintype": "finite set", "Finite": "finite set", "Infinite": "infinite set",
    "TopologicalSpace": "topological space", "MetricSpace": "metric space",
    "CompactSpace": "compact space", "CompleteSpace": "complete space",
    "AddSemigroup": "additive semigroup", "AddMonoid": "additive monoid",
    "AddCommMonoid": "commutative additive monoid", "AddGroup": "additive group",
    "MonoidWithZero": "monoid with zero", "AddMonoidWithOne": "additive monoid with natural-number casts",
    "AddZeroClass": "set with addition and an additive identity",
    "MulOneClass": "set with multiplication and a multiplicative identity",
    "MulZeroClass": "set with multiplication and an absorbing zero",
    "SubtractionMonoid": "additive monoid with subtraction and involutive negation",
}
# These are presentation rules for class assumptions, independent of proof recovery.
STRUCTURE_PROPERTIES = {
    "IsDomain": "is a domain", "IsReduced": "is reduced", "Nontrivial": "has at least two elements",
    "IsOrderedRing": "has order-preserving addition and multiplication by nonnegative elements, with zero at most one",
    "IsStrictOrderedRing": "has order-preserving and order-reflecting addition, strictly increasing multiplication by positives, and zero below one",
    "IsOrderedAddMonoid": "has order-preserving addition",
    "IsOrderedCancelAddMonoid": "has addition that preserves and reflects the order",
    "AddLeftStrictMono": "has strictly increasing left translations",
    "AddRightStrictMono": "has strictly increasing right translations",
    "AddLeftMono": "has order-preserving left translations",
    "AddRightMono": "has order-preserving right translations",
    "PosMulMono": "has order-preserving multiplication on the left by nonnegative elements",
    "MulPosMono": "has order-preserving multiplication on the right by nonnegative elements",
    "PosMulStrictMono": "has strictly increasing multiplication on the left by positive elements",
    "MulPosStrictMono": "has strictly increasing multiplication on the right by positive elements",
    "AddLeftReflectLE": "has left translations that reflect the order",
    "AddRightReflectLE": "has right translations that reflect the order",
    "AddRightReflectLT": "has right translations that reflect strict inequalities",
    "Add": "has an addition operation", "Mul": "has a multiplication operation",
    "LE": "has a relation written as less than or equal to", "LT": "has a relation written as less than",
    "OrderBot": "has a least element", "HasDistribNeg": "has negation that distributes over multiplication",
    "ExistsAddOfLE": "has the property that a larger element can be written as the smaller plus a summand",
    "Decidable": "is decidable",
}
STRUCTURE_BUNDLES = {
    ("Ring", "LinearOrder", "IsStrictOrderedRing"): "linearly ordered ring",
    ("Ring", "PartialOrder", "IsOrderedRing"): "partially ordered ring",
    ("Semiring", "LinearOrder", "IsStrictOrderedRing"): "linearly ordered semiring",
    ("Semiring", "PartialOrder"): "semiring with a partial order",
}
STRUCTURE_ELEMENTS = {"Zero": "0", "One": "1"}
STRUCTURE_RELATIONS = {"ZeroLEOneClass": r"0\le 1\text{ in }"}
SCALAR_STRUCTURES = {"Module": "module", "Algebra": "algebra", "NormedSpace": "normed space"}
PREDICATES = {"NeZero": (r"\ne", "0")}
FUNCTIONS = {
    "Nat.gcd": (2, r"\gcd"), "Nat.lcm": (2, r"\operatorname{lcm}"),
    "Int.gcd": (2, r"\gcd"), "Int.lcm": (2, r"\operatorname{lcm}"),
    "Nat.choose": (2, r"\binom"), "Nat.factorial": (1, "!"),
    "Nat.Prime": (1, r"\operatorname{prime}"), "Nat.Coprime": (2, r"\operatorname{coprime}"),
    "Even": (1, r"\operatorname{even}"), "Odd": (1, r"\operatorname{odd}"),
    "max": (2, r"\max"), "min": (2, r"\min"), "abs": (1, r"\operatorname{abs}"),
    "Real.sqrt": (1, r"\sqrt"), "Real.exp": (1, r"\exp"), "Real.log": (1, r"\log"),
    "Real.sin": (1, r"\sin"), "Real.cos": (1, r"\cos"), "Real.tan": (1, r"\tan"),
    "Finset.card": (1, r"\operatorname{card}"), "Fintype.card": (1, r"\operatorname{card}"),
    "Finset": (1, r"\mathcal P_{\mathrm{fin}}"), "Set": (1, r"\mathcal P"),
    "Finset.sum": (2, "∑"), "Finset.prod": (2, "∏"),
    "Finset.range": (1, r"\operatorname{range}"), "Finset.image": (2, r"\operatorname{image}"),
    "Set.image": (2, r"\operatorname{image}"),
    "Multiset.card": (1, r"\operatorname{card}"),
    "Finset.val": (1, r"\operatorname{multiset}"),
    "Polynomial": (1, "[X]"), "Function.swap": (1, r"\operatorname{swap}"),
    "Nat.succ": (1, r"\operatorname{succ}"), "Nat.le": (2, "≤"),
    "Int.ofNat": (1, r"\iota"), "Int.negSucc": (1, r"\operatorname{negSucc}"),
    "Insert.insert": (2, r"\operatorname{ins}"), "insert": (2, r"\operatorname{ins}"),
    "some": (1, r"\operatorname{some}"),
    "Polynomial.degree": (1, r"\deg"), "Polynomial.natDegree": (1, r"\operatorname{natdeg}"),
    "Function.Injective": (1, r"\operatorname{injective}"), "Function.Surjective": (1, r"\operatorname{surjective}"),
    "Function.Bijective": (1, r"\operatorname{bijective}"), "Continuous": (1, r"\operatorname{continuous}"),
    "Monotone": (1, r"\operatorname{monotone}"), "StrictMono": (1, r"\operatorname{strictly\,increasing}"),
    "Filter.Tendsto": (3, r"\operatorname{Tendsto}"), "Tendsto": (3, r"\operatorname{Tendsto}"),
}
# Most named functions use f(x, y). These forms have customary mathematical layouts.
FUNCTION_LAYOUT = {
    "Finset.sum": "finite-fold", "Finset.prod": "finite-fold",
    "Nat.choose": "binomial", "Nat.factorial": "factorial", "Real.sqrt": "radical",
    "abs": "absolute", "Finset.card": "absolute", "Fintype.card": "absolute", "Multiset.card": "absolute",
    "Finset.range": "natural-initial-segment", "Finset.image": "image", "Set.image": "image",
    "Polynomial": "polynomial-ring", "Function.swap": "opposite", "Nat.succ": "successor", "Nat.le": "infix",
    "Int.negSucc": "negative-successor",
}
INFIX = {
    "≡": (2, r"\equiv"),
    "∨": (0, r"\lor"), "∧": (1, r"\land"), "∣": (2, r"\mid"), "=": (2, "="),
    "≠": (2, r"\ne"), "<": (2, "<"), "≤": (2, r"\le"), ">": (2, ">"), "≥": (2, r"\ge"),
    "∈": (2, r"\in"), "∉": (2, r"\notin"), "⊆": (2, r"\subseteq"), "⊂": (2, r"\subset"),
    "⊇": (2, r"\supseteq"), "⊃": (2, r"\supset"), "+": (3, "+"), "-": (3, "-"),
    "∪": (3, r"\cup"), "∩": (4, r"\cap"), "*": (4, r"\,"), "/": (4, "/"), "^": (5, "^"),
    "×": (4, r"\times"), "×ˢ": (4, r"\times"), "×'": (4, r"\times"),
    "•": (4, r"\cdot"), "%": (4, r"\bmod"),
    "⊔": (3, r"\vee"), "⊓": (4, r"\wedge"), "::": (3, r"\mathbin{\smallfrown}"),
    "++": (3, r"\mathbin{\smallfrown}"), ">>>": (3, r"\mathbin{\gg}"), "<<<": (3, r"\mathbin{\ll}"),
    "∘": (6, r"\circ"), "≍": (2, r"\simeq_{\mathrm{het}}"), "≃ₚ": (-2, r"\Longleftrightarrow"),
    "▸": (3, ""), "&&&": (3, r"\mathbin{\&}"), "!=": (2, r"\ne_{\mathbb B}"),
}
