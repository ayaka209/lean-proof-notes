# Compile and reproduce

Use Python 3.12. The preview was tested with Lean `v4.37.0-rc1` and the Mathlib revision below. Run commands from the repository root. The saved example works offline.

## Compile another Lean project

Build the project's imported modules first. Pass a Lean file and, optionally, a single qualified theorem name. Use `--module` to override the inferred module name. The compiler uses the Lake environment for a project with a Lake configuration.

```sh
cd examples/standalone
lake build
cd ../..
python tools/compile_proof.py examples/standalone/Use.lean SourceText.payload_endpoints --project examples/standalone --proof-detail compact --strict-notation --evidence evidence.json --github -o proof.md
```

## Follow a proof across files

The [example package](../examples/standalone) contains a three-file proof about natural numbers. The first theorem combines a strict and a weak inequality. The next theorem uses that rule twice. The last theorem concludes that the endpoints are unequal.

After building the package, compile one named theorem.

```sh
python tools/compile_proof.py examples/standalone/Trail.lean Trail.compare --follow-project --strict-notation --save-ir trail.json --evidence evidence.json --github -o compare.md
```

The [default manuscript](../examples/standalone/compare.md) repeats the relevant inequality beside its number in the final step. In the [compact manuscript](../examples/standalone/compare-compact.md) the number alone points back to the immediately preceding result. Use `--proof-detail full` for the explicit default, or `--proof-detail compact` to shorten the presentation.

To replay the included record offline, run

```sh
python tools/compile_proof.py examples/standalone/Trail.json --strict-notation --github -o compare.md
python tools/compile_proof.py examples/standalone/Trail.json --strict-notation --proof-detail compact --github -o compact.md
python tools/compile_proof.py examples/standalone/Trail.json --graph -o graph.json
```

Follow a call in `evidence.json` from its caller and graph occurrence to the callee. Its theorem record gives the number, module, source line and source digest. Two calls can point to the same theorem while supplying different premises. The compiler retains each declaration’s local scope and uses the notation from the module where that declaration was checked.

### Boundaries

- Use a trusted Lake project with sources under its root and modules built in `.lake/build/lib/lean`. Rebuild the imports after edits. The type fingerprint can catch a changed theorem type. It cannot establish that two proofs of the same type are identical.
- This mode follows project theorem applications. External library results stay cited. It does not recursively expand imported definitions or retrieve all the proof fields of imported objects.
- The saved record is for one target. It can contain whole imported modules, including declarations not shown in the manuscript. Review the record before sharing it.
- The supported outputs are the manuscript, evidence, saved record and graph. A missing project source for a local build or a mismatched recorded dependency stops compilation.

## Set up Mathlib

Install Lean and Lake using Elan. You can reuse an existing compatible Mathlib checkout. To make a sibling checkout at the tested revision, run

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout cdb08df4ae069b7f33b0993a5042c7fb4d32b502
cd ../mathlib4
lake exe cache get
cd -
```

Return to the compiler repository if your shell does not support `cd -`. Substitute your checkout path for `../mathlib4` below.

## Compile and inspect a proof

```sh
python tools/compile_proof.py examples/school/School.lean --project ../mathlib4 --strict-notation --save-ir school.json --github -o school.md
python tools/compile_proof.py school.json School.evenSum --github -o even.md
python tools/compile_proof.py school.json School.evenSum --graph -o graph.json
python tools/compile_proof.py school.json School.evenSum --methods -o methods.json
```

Use `--trace` for changes to goals or `--terms` for proof terms. Use `--expand-simp` to expose captured simplification steps. Each inspection mode writes its own output file. Keep generated paths separate from your inputs.

## Render on GitHub

Use `--github` for a manuscript displayed on GitHub. The compiler emits [fenced math blocks](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions), keeps row separators away from line endings and uses `\mathop` with `\mathrm` for named operators. This preserves the line ranges in the evidence file. Omit the flag for standard `$$` displays in other viewers.

## Trace manuscript premises

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --proof-detail compact --strict-notation --evidence evidence.json --github -o proof.md
```

`--proof-detail full` is the default. Compact mode can share deductions and shorten nearby references. `--evidence` requires a closed projection and exports the links between displayed deductions and the proof graph. See [how to read them](ir.md).

## Check an induction in Lean

```sh
python tools/compile_proof.py examples/induction/Power.lean PairedProofs.powerTerm --project ../mathlib4 --strict-notation --induction-certificate Replay.lean --github -o power.md
```

The compiler submits a reconstructed proof to Lean before writing the certificate. This mode takes one source theorem and uses full detail. The [checked replay](../examples/induction/Replay.lean) covers the term proof. The [manuscript](../examples/induction/proof.md) contains both induction proofs in compact mode.

## Run the checks

```sh
python tests/reproduce.py
python tests/reproduce.py --mathlib ../mathlib4
python tests/project_proof_test.py
```

The first command compares the offline manuscript and tests missing data. The second also builds the standalone project, generates all six manuscripts in a temporary directory, compares them with the committed files, checks the certificate and exercises an unsupported replay. The third command uses Lean and Lake without Mathlib to check cross-file resolution, local case assumptions, offline replay and mismatched dependencies. Leave Python assertions enabled. The [test script](../tests/reproduce.py) contains the precise options. The school examples use ordinary strict layout. The other five groups use compact layout with evidence and strict notation.
