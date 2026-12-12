# What can go wrong?

Lean checks the source. Recovering a readable deduction from that source is a separate task. In particular, short references can be hard to locate, a name can be too generic, and a correct conversion can be redundant. In the [even-sum example](../examples/school/proof.md), the proof displays a distributive identity and then its reverse. Both steps remain in the direct output.

A normal manuscript can contain a **Gap** when the compiler cannot explain a step. For a broken dependency graph the CLI can stop earlier, before it writes a manuscript. `--evidence` requires a closed proof projection. `--strict-notation` checks for detected Lean notation leaks. Neither flag measures reader understanding.

## Three reproducible failures

### Strong induction has no replay certificate

The [source theorem](../examples/limitations/Limits.lean) uses strong induction. At stage $k$ its step can invoke the result at every smaller index. The replay generator currently reconstructs a base case and a successor with one induction hypothesis.

After [building the standalone environment](workflows.md#compile-another-lean-project), run

```sh
python tools/compile_proof.py examples/limitations/Limits.lean Limits.stronger --project examples/standalone --induction-certificate unsupported.lean -o unsupported.md
```

Expect exit status 2 and `the selected proof is outside the supported natural-number induction fragment`. No certificate is produced. This tests the boundary of replay, even if the ordinary manuscript can cite the induction principle.

### A proof input goes missing

The offline test removes the proof of one direction of divisibility from a temporary copy of the gcd example. The graph report identifies a missing proof occurrence. Manuscript generation fails and preserves the previous file.

### A record lacks declaration information

A second test drops `notationInfo` from a fresh copy of the record to simulate an incomplete cache. Strict layout refuses to generate the manuscript. Re-extract the record from Lean source to restore the notation inventory.

Both altered records are deliberate negative tests. Reproduce them with `python tests/reproduce.py`. The [test code](../tests/reproduce.py) leaves the published record untouched.

## Interpreting a successful run

- The compiler follows the argument chosen in Lean. A long chain of low-level deductions may remain long.
- Mathematical names depend on declarations, checked notation, docstrings and a limited presentation vocabulary. A missing description can leave a local symbol or a declaration reference. See [notation extensions](notation.md).
- For an opaque object or a chain of aliases, a field projection may lack the checked link needed to explain its construction.
- The examples illustrate selected capabilities. They give no estimate of coverage across all Lean projects.
