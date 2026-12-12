# Roadmap

## Next question

Can a reader reconstruct a deduction from an unfamiliar Lean project, including the local assumptions and the source of each premise?

Our earlier [OpenAI sample](THIRD_PARTY.md#openai-lean-formalizations) helped us develop the compiler. Nineteen of its twenty regression targets came from one finite probability file. We will keep those examples for regression checks and measure transfer on separate projects.

## 1. Follow a proof across files

The first [cross-file example](docs/workflows.md#follow-a-proof-across-files) uses elementary inequalities. The tests also cover equality chains. Follow a citation to the declaration Lean resolved, preserve its assumptions and show a shared proof once. Check a same-file forwarding theorem, repeated calls across files and a call that belongs to only one case. Missing evidence must remain visible. A saved record should reproduce the same manuscript offline.

Ask readers to locate a premise and identify where it is valid. Record unfamiliar concepts separately. A subject specialist should assess whether the mathematical explanation is faithful. Broader transfer testing comes after this pilot.

## 2. Establish a baseline on unfamiliar projects

**Status** — We selected twelve projects from a [fixed OpenAI catalogue](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/formalization.yaml). Six pilot files have had their imports inspected. We have no compilation scores for these projects yet.

| Area | Pilot project | What to inspect |
| --- | --- | --- |
| Analysis | Daugavet | Which facts about an existential witness survive unpacking? |
| Group theory | Hyperbolic | Which instance and numerical bounds justify each property? |
| Linear algebra | SpectralBooks | Do the local assumptions stay in scope during a calculation? |
| Measure theory | Falconer | Can the reader get from a short citation to its supporting argument? |
| Computability | UniqueGames | Are the parameters and inequality hypotheses of a cited theorem clear? |
| Algebraic geometry | StableCoordinate | Is each component of a bundled conclusion justified? |

All six entry files import other OpenAI modules. First build their dependencies in the pinned upstream environment and check each source independently of extraction. Start with the measure theory example. Its [catalogued theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/MeasureTheory/Falconer/Main.lean) cites another result in the same file. Check both the citation and the proof it refers to.

Record the baseline compiler revision and run it before changing any further recovery rules. Keep every selected project in the report, including build failures. Report direct citations separately from multi-step reasoning.

## 3. Find the first point of failure

Record source build, extraction, premise graph, proof projection, strict notation and rendered output separately. Report counts against all selected targets and against the inputs that reached each stage. Keep the original artifacts so readers can inspect an apparently successful proof.

For each failure, identify the missing evidence or unsupported structure. A recovery rule must work on a second proof and reject a case where the evidence is missing. Keep declaration-specific presentation choices in the notation layer. Recheck the old regressions and the pilot after each group of changes.

## 4. Test the frozen changes

Reserve one different project in each area until the rules and scoring criteria are frozen. Compare the baseline and revised compiler on the same inputs. Check for shared proof dependencies before treating projects as independent. Report overlap, regressions and unresolved cases. Six projects provide an initial transfer check, with limited evidence about any one field.

## 5. Measure what a reader can recover

Ask readers to locate the premises of a marked step, explain which assumptions are local and flag missing or redundant deductions. Compare numbered references alone with numbers plus formulas. Hold the proof and distance fixed while varying intervening citations. Track errors and lookup time separately from compiler success.

Then repeat the evaluation outside OpenAI with unfamiliar Mathlib proofs and a project that defines its own structures and notation. Publish the selection procedure, compiler revisions, unedited outputs and failure counts alongside any coverage claim.
