# Lean Proof Reader

**Research preview** · [Tagged release](https://github.com/ayaka209/lean-proof-notes/releases/tag/v0.1.0-alpha) · Cross-file support is available on `main`.

Turn a checked Lean proof into a mathematical argument in Markdown. Follow a numbered fact back to its premises, compare two proofs of the same statement, or inspect the dependency graph. Compilation is deterministic and uses no language model.

[Read the elementary proofs](examples/school/proof.md) · [Compare two proofs](examples/paired-proofs/proof.md) · [Known limitations](docs/limitations.md)

## Try it offline

Use Python 3.12 from the repository root. The included proof record needs only the Python standard library.

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --strict-notation --proof-detail compact --evidence evidence.json --github -o proof.md
```

Open `proof.md` on GitHub or in a viewer that supports fenced math. Omit `--github` for a viewer that uses `$$` displays. Both arguments prove that $\gcd(m,n+m)=\gcd(m,n)$. The first proves divisibility in both directions. The second specializes an existing result.

Look for `[F1.3]`. Its inputs, `[F1.2]` and `[F1.1]`, say that the same number divides $n+m$ and $m$. Subtracting gives divisibility of $(n+m)-m$. The next step simplifies this to $n$. The evidence file records where those inputs came from.

## Follow a proof across files

[Full proof](examples/standalone/compare.md) · [Compact proof](examples/standalone/compare-compact.md) · [Source and setup](docs/workflows.md#follow-a-proof-across-files)

Three files prove that $a < b$, $b \le c$ and $c \le d$ imply $a \ne d$. Look for the two uses of Theorem 1 in Theorem 2. The proof appears once and each application retains its own inputs.

```sh
python tools/compile_proof.py examples/standalone/Trail.json --strict-notation --evidence evidence.json --github -o compare.md
```

The included record runs offline. For Lean source, use `--follow-project` with a theorem name. Full detail is the default. Add `--proof-detail compact` to shorten nearby references.

## Compile Lean source

Use Lean `v4.37.0-rc1` with Lake. This example builds a small project with no Mathlib dependency.

```sh
cd examples/standalone
lake build
cd ../..
python tools/compile_proof.py examples/standalone/Use.lean --strict-notation --github -o proof.md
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

[Roadmap](ROADMAP.md) · [Method](docs/methodology.md) · [Proof records](docs/ir.md) · [Extend notation](docs/notation.md) · [Releases](CHANGELOG.md)

## Acknowledgments

We used 26 Lean declarations from [OpenAI's math repository](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean) to develop and regression-test the compiler. [Sources and revision](THIRD_PARTY.md#openai-lean-formalizations)

## License

The compiler is available under [MIT](LICENSE). See [third-party notices](THIRD_PARTY.md) for the Mathlib excerpt and upstream material.

© 2026 ayaka209. This README is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
