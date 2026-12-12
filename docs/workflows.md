# Compile and reproduce

Use Python 3.12. The preview was tested with Lean `v4.37.0-rc1` and the Mathlib revision below. Run commands from the repository root. The saved example works offline.

## Compile another Lean project

Build the project's imported modules first. Pass a Lean file and, optionally, a single qualified theorem name. Use `--module` to override the inferred module name. The compiler uses the Lake environment for a project with a Lake configuration.

```sh
cd examples/standalone
lake build
cd ../..
python tools/compile_proof.py examples/standalone/Use.lean SourceText.payload_endpoints --project examples/standalone --proof-detail compact --strict-notation --evidence evidence.json -o proof.md
```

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
python tools/compile_proof.py examples/school/School.lean --project ../mathlib4 --strict-notation --save-ir school.json -o school.md
python tools/compile_proof.py school.json School.evenSum -o even.md
python tools/compile_proof.py school.json School.evenSum --graph -o graph.json
python tools/compile_proof.py school.json School.evenSum --methods -o methods.json
```

Use `--trace` for changes to goals or `--terms` for proof terms. Use `--expand-simp` to expose captured simplification steps. Each inspection mode writes its own output file. Keep generated paths separate from your inputs.

## Trace manuscript premises

```sh
python tools/compile_proof.py examples/paired-proofs/PairedProofs.json --proof-detail compact --strict-notation --evidence evidence.json -o proof.md
```

`--proof-detail full` is the default. Compact mode can share deductions and shorten nearby references. `--evidence` requires a closed projection and exports the links between displayed deductions and the proof graph. See [how to read them](ir.md).

## Check an induction in Lean

```sh
python tools/compile_proof.py examples/induction/Power.lean PairedProofs.powerTerm --project ../mathlib4 --strict-notation --induction-certificate Replay.lean -o power.md
```

The compiler submits a reconstructed proof to Lean before writing the certificate. This mode takes one source theorem and uses full detail. The [checked replay](../examples/induction/Replay.lean) covers the term proof. The [manuscript](../examples/induction/proof.md) contains both induction proofs in compact mode.

## Run the checks

```sh
python tests/reproduce.py
python tests/reproduce.py --mathlib ../mathlib4
```

The first command compares the offline manuscript and tests missing data. The second also builds the standalone project, generates all six manuscripts in a temporary directory, compares them with the committed files, checks the certificate and exercises an unsupported replay. Leave Python assertions enabled. The [test script](../tests/reproduce.py) contains the precise options. The school examples use ordinary strict layout. The other five groups use compact layout with evidence and strict notation.
