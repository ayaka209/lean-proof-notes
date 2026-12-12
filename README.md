# Lean Proof Reader

**v0.1.0-alpha** · Research preview

Turn a checked Lean proof into a mathematical argument in Markdown. Follow a numbered fact back to its premises, compare two proofs of the same statement, or inspect the dependency graph. Compilation is deterministic and uses no language model.

[Read the elementary proofs](examples/school/proof.md) · [Compare two proofs](examples/paired-proofs/proof.md) · [Known limitations](docs/limitations.md)

## Try it offline

Use Python 3.12 from the repository root. The included proof record needs only the Python standard library.

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --strict-notation --proof-detail compact --evidence evidence.json -o proof.md
```

Open `proof.md` in a Markdown viewer with math support. Both arguments prove that $\gcd(m,n+m)=\gcd(m,n)$. The first proves divisibility in both directions. The second specializes an existing result.

Look for `[F1.3]`. Its inputs, `[F1.2]` and `[F1.1]`, say that the same number divides $n+m$ and $m$. Subtracting gives divisibility of $(n+m)-m$. The next step simplifies this to $n$. The evidence file records where those inputs came from.

## Compile Lean source

Use Lean `v4.37.0-rc1` with Lake. This example builds a small project with no Mathlib dependency.

```sh
cd examples/standalone
lake build
cd ../..
python tools/compile_proof.py examples/standalone/Use.lean --strict-notation -o proof.md
```

For your own project, build its imports and pass `--project PATH`. Run Lean and Lake only on projects you trust. [Setup and reproduction](docs/workflows.md)

## Explore the examples

| Example | What to look for | Files |
| --- | --- | --- |
| Elementary algebra | Witnesses, rewrites and a bound from a square | [Lean](examples/school/School.lean) · [Proofs](examples/school/proof.md) |
| Two proofs of a gcd identity | Different premises for the same conclusion | [Lean](examples/paired-proofs/PairedProofs.lean) · [Proofs](examples/paired-proofs/proof.md) |
| Induction | Base case, successor case and Lean replay | [Lean](examples/induction/Power.lean) · [Proofs](examples/induction/proof.md) · [Certificate](examples/induction/Replay.lean) |
| Geometric sums | Cases and contradictions | [Lean](examples/case-analysis/Series.lean) · [Proofs](examples/case-analysis/proof.md) |
| Continuous and algebraic maps | Properties supplied by a construction | [Lean](examples/constructions/ConstructionUse.lean) · [Proofs](examples/constructions/proof.md) |
| A project without Mathlib | Names and references from local declarations | [Lean](examples/standalone/Use.lean) · [Proof](examples/standalone/proof.md) |

## What the checks cover

A `Gap` marks an unresolved step in an ordinary draft. Evidence mode requires a closed proof projection. Strict notation rejects detected Lean syntax leaks. Even when both checks pass, a formula may be hard to read, a name may be generic, or a step may need further explanation. Only a limited induction fragment has Lean replay. [Reproduce three failure cases](docs/limitations.md)

[Method](docs/methodology.md) · [Proof records](docs/ir.md) · [Extend notation](docs/notation.md) · [Releases](CHANGELOG.md)

## License

The compiler is available under [MIT](LICENSE). See [third-party notices](THIRD_PARTY.md) for the Mathlib excerpt and upstream material.

© 2026 ayaka209. This README is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
