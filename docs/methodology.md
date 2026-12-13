# From Lean terms to mathematical arguments

## Proof fidelity

1. Keep the full checked dependency graph in the IR, including evidence inside data. Record omissions in the presentation layer only.
2. Preserve the original proof route. Full detail is the default. Compact detail may contract steps on that route. Never substitute an alternative argument, even if Lean accepts it.
3. Respect scope. Share only identical checked deductions with the same ordered dependencies and bindings available at the destination. Discharge assumptions inside their own blocks.
4. Make exposition configurable. A previous theorem can be cited directly when the checked proof invokes it. Similar statements do not license replacement.
5. Keep every contraction traceable to the original steps, inputs and conclusion. When evidence is insufficient, retain the steps or report a gap.

### Auditing a rewrite

Start at the displayed conclusion and follow its original incoming edges. A contraction must have the same external premises and preserve the order of dependent steps. Compare proof identities as well as result expressions. Two proofs of the same proposition can use different arguments, even when their typeset lines coincide. Missing identities prevent sharing.

For sibling branches, check each free binding at the proposed destination and check the projected block again after moving a prefix. A proof of a negation ends when the local assumption leads to falsity. If a later theorem takes that negation and another premise to derive a result, show that application separately, even when it is the only use of the negation.

Use `--proof-detail full` to inspect the route and `--proof-detail compact` to request contractions. Use `--evidence` to inspect the source occurrences and premise edges. These checks constrain presentation. They do not certify every sentence of the manuscript.

## What has to survive compilation?

Suppose $d$ divides both $n+m$ and $m$. A reader can subtract the second multiple from the first, then use $(n+m)-m=n$. A proof that simply prints $d \mid n$ hides which two facts were used and where the arithmetic conversion occurred.

The [two gcd proofs](../examples/paired-proofs/PairedProofs.lean) reach the same equality differently. One applies divisibility rules twice. The other instantiates a library theorem. The [two manuscripts](../examples/paired-proofs/proof.md) should retain that difference. This comparison tests whether a reader can recover the argument that Lean checked.

## Find premises in the checked term

Lean elaborates syntax, resolves implicit arguments and instances, and checks a proof term. Tactic snapshots record changes of goals. Consecutive snapshots alone cannot tell us which earlier facts a step uses. A tactic may close one branch while another remains open.

The extractor follows applications in the term. It records where a rule was used, which proof arguments were supplied and which local bindings those arguments refer to. Two occurrences of the same rule can use different hypotheses. The graph keeps these occurrences separate. A premise that belongs to one branch cannot justify a deduction in a sibling branch.

## Build a proof a reader can follow

Each recovered block has a goal, available assumptions, steps and a conclusion. A direct citation can close a block in one step. A derived premise may require a child block, for example when an implication introduces a temporary assumption. The parent receives the resulting implication. The temporary assumption stays local.

In the [geometric sums](../examples/case-analysis/proof.md), the zero-length case conflicts with the hypothesis on the number of terms. To explain a contradiction the compiler follows the proof of the conflict, including the local case assumption. The contradictory case cannot supply a fact in the remaining cases.

## Look inside mathematical objects

Consider the constant map $y \mapsto x$. A continuous map packages a function together with evidence of continuity. A theorem that projects the continuity field can look circular if the manuscript presents only the property being projected.

The [construction example](../examples/constructions/proof.md) traces the projection to the local definition and gives its construction proof a label. The same mechanism applies to maps that preserve the unit element. The compiler needs a checked connection between the object and its fields. An opaque definition can leave this connection unavailable.

## Shorten the manuscript

Use a short reference when the reader can locate its premise immediately. The compact renderer uses numbers alone for contiguous inputs in the same block. It can repeat a formula beside the number when deductions intervene or a fact comes from an enclosing block. This proximity rule is a provisional design choice. We have no reader study establishing an optimal distance.

The compact view can fold a single-use conversion or share adjacent subproof steps when the checked terms and bindings support it. The evidence records how displayed steps relate to the original occurrences.

## What is verified?

The graph checker checks premise links and scope. Evidence mode requires a closed projection. Strict notation audits the displayed formulas. The induction replay reconstructs a Lean proof for a supported fragment and checks it in Lean.

There is still a separate question of whether a typeset formula conveys the intended meaning. These checks do not establish equivalence between arbitrary Markdown and a Lean term. For reproducible boundaries, see the [failure cases](limitations.md).
