# Attribution

The compiler and original examples are distributed under the [MIT license](LICENSE).
The [README](README.md) retains the project's original CC BY 4.0 notice.

[Series.lean](examples/case-analysis/Series.lean) adapts two proofs from
[GeomSum.lean in Mathlib](https://github.com/leanprover-community/mathlib4/blob/cdb08df4ae069b7f33b0993a5042c7fb4d32b502/Mathlib/Algebra/Order/Ring/GeomSum.lean).
Copyright (c) 2019 Neil Strickland. The excerpt imports the supporting results and
uses a separate namespace. It remains under the [Apache License 2.0](LICENSE-APACHE).

Generated manuscripts and saved proof data may contain declaration statements,
documentation and source references from [Mathlib](https://github.com/leanprover-community/mathlib4)
and [Lean](https://github.com/leanprover/lean4). The [Apache License 2.0](LICENSE-APACHE)
applies to upstream material under that license. Lean and Mathlib are installed separately.

## OpenAI Lean formalizations

OpenAI, [*math*, Lean formalizations](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean), revision [`231fff3d84657fd4e36282e32c099d048bbe6b68`](https://github.com/openai/math/commit/231fff3d84657fd4e36282e32c099d048bbe6b68) ([license](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/LICENSE)).

We used six declarations for development and twenty for regression checks. They came from three source files.

- [Basic.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Algebra/Finitistic/Basic.lean)
- [FiniteProbability.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/DiscreteConvexity/FiniteProbability.lean)
- [ScalarAverage.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PeriodicTiling/ScalarAverage.lean)

These files were external test inputs. This distribution does not bundle them.
The geometric series proofs in the public examples come from Mathlib, as credited above.
