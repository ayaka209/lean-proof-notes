# Reading a proof record

The [offline example](../examples/paired-proofs/PairedProofs.json) contains a `lean-proof-ir-3` record. It captures a source module, source digest, Lean version, imports, declaration records, notation data and tactic observations. Treat these as versioned compiler data. Re-extract the source after changing a definition or its imports.

## Follow one deduction

Run the [evidence command](workflows.md#trace-manuscript-premises) and open `evidence.json` beside `proof.md`.

1. Find `F1.3` under `theorems` in the evidence. This is a label for an intermediate result. `L3` is a library citation in that theorem.
2. Follow its `premises` to the earlier facts and inspect `graphOccurrences`. An occurrence identifies a particular use, even if another use has the same conclusion.
3. In the saved record, locate the matching entry in `declarations` by name. Match those occurrence IDs against `premiseGraph.nodes`. A rule application records its callee and arguments. Proof inputs can lead to earlier applications or scoped bindings.
4. For proof obligations inside data, inspect `premiseGraph.dataNodes` as well. The evidence can contain a `constructions` section for properties of constructed objects.

Line ranges in `lines` are one-based and inclusive. A suppressed step can have an empty list. A folded step may refer to a displayed step through `displayedWith`. The trace and the dependency graph answer different questions. Use `--trace` to inspect tactic observations and `--graph` to follow inputs.

## Reading diagnostics

A graph report includes `gaps`. A missing occurrence or a binding outside its scope means the compiler cannot justify that connection from this record. A complete graph may still have an unsupported presentation. See [limitations](limitations.md).
