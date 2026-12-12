# Changelog

## Unreleased

- Follow checked project theorem calls across files with `--follow-project`. Compare the default full proof with optional compact output and replay the saved proof offline.

- Add `--github` for GitHub-compatible display math and regenerate all six example groups.
- Credit the OpenAI Lean sources used during development and regression testing.

## v0.1.0-alpha

First public research preview of Lean Proof Reader.

- Compile Lean source or a saved proof record to Markdown.
- Inspect proof dependencies, scoped assumptions and method evidence.
- Trace compact deductions to their inputs and inspect construction proofs.
- Replay a supported natural-number induction proof in Lean.
- Reproduce six example groups and three failure checks.

Start with the [offline example](README.md#try-it-offline). See [limitations](docs/limitations.md) before using a manuscript as a mathematical explanation.
