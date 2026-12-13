# Proof compiler rules

## Generalization is required

- Use sample proofs to discover missing capabilities and test general rules. Never add a compiler branch, exception, or output override for an individual theorem or sample. A sample's theorem name, source path, identifier spelling, or expected manuscript text must never determine which proof rule applies.
- Recover proof structure from Lean's checked terms, types, binder identities, and dependencies. Each proof block must retain its goal, required premises, local assumptions, and conclusion. Keep any structure the compiler cannot recover explicit as a gap or diagnostic.
- Explain a structural law where the proof uses it. Follow the chosen instance path to the actual source in scope. Keep unused laws out of the proof and reuse an explanation when the source is already clear. Keep the scope and meaning of the theorem's stated assumptions.
- Keep notation rules separate from proof recovery. Use notation rules to choose a conventional presentation. Require checked evidence for a rewrite beyond a change of notation.
- Before adding hand-written mathematical vocabulary, try a reusable description based on checked declarations, instance dependencies, inherited structures, and library documentation. Verify the approach on another declaration and test a case where the required evidence is missing. Consider a manual mapping only after recording why the reusable approach does not cover the case. Keep any mapping in the notation vocabulary.
- Verify a new proof recovery rule on a second theorem with the same structure or a substantially different Lean proof of the same structure. Test across mathematical areas before claiming the rule transfers across them.

## Proof fidelity

1. Keep the full checked dependency graph in the IR, including evidence inside data. Record omissions in the presentation layer only.
2. Preserve the original proof route. Full detail is the default. Compact detail may contract steps on that route. Never substitute an alternative argument, even if Lean accepts it.
3. Respect scope. Share only identical checked deductions with the same ordered dependencies and bindings available at the destination. Discharge assumptions inside their own blocks.
4. Make exposition configurable. A previous theorem can be cited directly when the checked proof invokes it. Similar statements do not license replacement.
5. Keep every contraction traceable to the original steps, inputs and conclusion. When evidence is insufficient, retain the steps or report a gap.
