"""Render scoped Lean judgments. No theorem, tactic or domain dispatch."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from proof_ir import lower, proof_events
from premise_graph import check_premises, construction_fields, construction_row
from mathlib_labels import build_map, ReferenceBook, SymbolBook
from graph_proof import structured_rules


ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "mathlib4"
LAKE_FILES = ("lakefile.toml", "lakefile.lean")


def lake_executable():
    return shutil.which("lake") or Path.home() / ".elan/bin/lake.exe"


def source_project(source, project=None):
    if project is not None:
        return project.resolve()
    source = source.resolve()
    for folder in source.parents:
        if any((folder / name).is_file() for name in LAKE_FILES):
            return folder
        if (folder / "lean-toolchain").is_file():
            return folder
    if source.is_relative_to(ROOT) and any((PROJECT / name).is_file() for name in LAKE_FILES):
        return PROJECT
    return source.parent


def lean_command(project, *args):
    if any((project / name).is_file() for name in LAKE_FILES):
        return [str(lake_executable()), "env", "lean", *args]
    return ["lean", *args]


def extract(source, module, project=None, *, structure_docs=False):
    source = source.resolve()
    project = source_project(source, project)
    if module is None:
        module = (".".join(source.relative_to(project).with_suffix("").parts)
                  if source.is_relative_to(project) else source.stem)
    with tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp) / "symbols.json"
        command = lean_command(project, "--run", str(ROOT / "tools/ProofReader.lean"),
                               str(source), module, str(raw), "--symbols")
        if structure_docs:
            command.append("--structure-docs")
        subprocess.run(command, cwd=project, check=True)
        data = json.loads(raw.read_bytes())
    data["module"] = module
    data["sha256"] = sha256(source.read_text(encoding="utf-8").encode()).hexdigest()
    return lower(data)


def load(path, module=None, project=None, *, structure_docs=False):
    if path.suffix == ".lean":
        return extract(path, module, project, structure_docs=structure_docs)
    project = project or PROJECT
    data = json.loads(path.read_bytes())
    if data.get("format") in {"lean-symbols-1", "lean-symbols-2", "lean-proof-ir-2", "lean-proof-ir-3"}:
        ir = lower(data)
        if ir["format"] == "lean-proof-ir-2" and any("premiseGraph" not in r for r in ir["declarations"]):
            name = ir.get("module")
            if name and ir.get("sha256"):
                relative = Path(*name.split(".")).with_suffix(".lean")
                for source in (path.parent / relative.name, project / relative):
                    if source.is_file() and sha256(source.read_text(encoding="utf-8").encode()).hexdigest() == ir["sha256"]:
                        return extract(source, name, project)
        return ir
    if data.get("schema") == 1 and "source" in data:
        source = project / data["source"]
        if source.is_file() and sha256(source.read_text(encoding="utf-8").encode()).hexdigest() == data.get("sha256"):
            return extract(source, data["module"], project)
    raise ValueError("Expected a proof record or a matching local Lean source.")


def render(data, theorem=None, terms=False, trace=False, *, fold_simp=True, strict_notation=False,
           evidence=None, compact=False, type_names=None, operator_layouts=None, project_plan=None):
    from math_layout import (article, checked_notation, notation_audit, notation_book, operator_layout_book,
                             type_name_book, NotationAudit)
    from proof_expr import CheckedNotation
    from type_names import type_names_from_docs
    # An expression's printed text and its binder IDs only identify it within
    # the module where it was elaborated. Never pool notation across modules.
    contexts = {}

    def context_for(ir):
        if id(ir) not in contexts:
            notation = ir.get("notationInfo")
            if strict_notation and notation is None and not (terms or trace):
                raise ValueError("Strict layout needs a notation inventory. Extract a new record from the Lean source.")
            checked = None if trace or terms else CheckedNotation(ir.get("checkedNotation", {}))
            docs = {name: entry.get("doc") for name, entry in (notation or {}).items()}
            docs.update(ir.get("notationOperatorDocs", {}))
            contexts[id(ir)] = (build_map(ir), notation, checked, type_names_from_docs(docs, type_names))
        return contexts[id(ir)]

    modules = ({ir["module"]: ir for ir in project_plan.values()}.values()
               if project_plan else [data])
    by_name = {r["name"]: r for ir in modules for r in ir["declarations"]
               if not project_plan or project_plan.get(r["name"]) is ir}
    rows = ([by_name[name] for name in project_plan] if project_plan else
            sorted(data["declarations"], key=lambda d: (d["start"], d["name"])))
    numbers = {d["name"]: i for i, d in enumerate(rows, 1)}
    fields, field_modules = {}, {}
    if not (terms or trace):
        for ir in modules:
            for key, field in construction_fields(ir):
                fields[key] = field
                field_modules[key] = ir
    requested = {}
    selected = set(by_name)
    if theorem and not project_plan:
        roots = [d["name"] for d in rows if theorem in (d["name"], d["display"])]
        if not roots:
            for key in fields:
                if key[0] == theorem:
                    requested[key] = f"C{len(requested) + 1}"
        if len(roots) != 1 and not requested:
            raise ValueError("The theorem name is missing or ambiguous.")
        selected = set()
        pending = roots
        while pending:
            name = pending.pop()
            if name not in selected:
                selected.add(name)
                pending.extend(n for n in by_name[name]["uses"] if n in by_name)
    blocks = []
    leaks = []
    published = {}
    published_notation = set()
    theorem_line = 1
    proof_evidence = {}
    def manuscript_rows():
        for row in rows:
            if row["name"] in selected:
                yield row, project_plan[row["name"]] if project_plan else data
        # Rendering a proof can request an earlier construction. Only queue
        # fields reached from a displayed proof, once per declaration and slot.
        emitted = set()
        while len(emitted) < len(requested):
            key = next(k for k in requested if k not in emitted)
            if key not in fields:
                raise ValueError(f"Missing construction proof for {key[0]} / {key[1]}")
            emitted.add(key)
            row = construction_row(key, fields[key], requested[key])
            numbers[row["name"]] = len(numbers) + 1
            yield row, field_modules[key]

    construction_evidence = {}
    for row, module_ir in manuscript_rows():
        check_premises(module_ir, row)
        mapping, notation, checked, type_labels = context_for(module_ir)
        if not (trace or terms):
            graph = row.get("premiseGraph", {})
            declarations = graph.get("declarations", {})
            rules = structured_rules(graph) | {
                name for name in declarations if (notation or {}).get(name, {}).get("eliminationRule")
            }
            book = ReferenceBook(mapping, declarations, rules, published=published)
            book.construction_labels = requested
            context = notation_book.set(SymbolBook(notation, structures=module_ir.get("structureInfo"),
                                                    published=published_notation if compact else None)
                                        if notation is not None else None)
            audit = NotationAudit()
            audit_context = notation_audit.set(audit)
            checked_context = checked_notation.set(checked)
            type_name_context = type_name_book.set(type_labels)
            operator_layout_context = operator_layout_book.set(operator_layouts or {})
            construction = row.get("construction")
            needs_graph = construction or any(n.get("constructionUse") for n in graph.get("nodes", ()))
            record = {"theoremLine": theorem_line} if evidence is not None or compact or needs_graph or project_plan else None
            try:
                events = list(proof_events(row)) if record is None else ()
                # A construction can reference a theorem outside the selected
                # manuscript. Register its actual statement as a cited result.
                labels = {row["name"]: numbers[row["name"]]} if construction else numbers
                paper = article(row, events, labels, fold_simp=fold_simp, book=book, evidence=record, compact=compact)
            except ValueError as exc:
                if record is not None:
                    raise ValueError(f"Proof evidence for {row['display']}: {exc}") from exc
                raise
            finally:
                operator_layout_book.reset(operator_layout_context)
                type_name_book.reset(type_name_context)
                checked_notation.reset(checked_context)
                notation_audit.reset(audit_context)
                notation_book.reset(context)
            paper, diagnostics = audit.finish(paper)
            blocks.append(paper)
            published.update(book.used)
            if record is not None:
                if construction:
                    construction_evidence[construction["label"]] = {**construction, **record}
                else:
                    if project_plan:
                        record.update(number=numbers[row["name"]], source=row["source"],
                                      sha256=module_ir["sha256"])
                    if expansion := row.get("statementExpansion"):
                        record["statementExpansion"] = expansion
                    proof_evidence[row["name"]] = record
                theorem_line += paper.count("\n") + 2
            leaks.extend(f"{row['display']} / {diagnostic}" for diagnostic in diagnostics)
            continue
        label = f"[{numbers[row['name']]}]"
        lines = [f"{label} {row['display']} : {row['statement']}"]
        deps = sorted({numbers[n] for n in row["uses"] if n in numbers})
        if deps:
            lines.append("  ↖ " + ", ".join(f"[{i}]" for i in deps))
        events = [s for s in data["steps"] if row["start"] <= s["span"]["startByte"]
                  and s["span"]["endByte"] <= row["end"] and s.get("syntaxKind") != "term"]
        # Each line is one observation, never an inferred implication between
        # neighboring snapshots. Nested observations finish before their wrapper.
        events.sort(key=lambda s: (s["span"]["endByte"], -s["span"]["startByte"]))
        seen = set()
        contexts = {}
        transitions = []

        def judgments(goals):
            result = []
            for g in goals:
                ctx = tuple(g["context"])
                if ctx:
                    if ctx not in contexts:
                        contexts[ctx] = f"Γ{len(contexts) + 1}"
                    prefix = contexts[ctx] + " "
                else:
                    prefix = ""
                result.append(f"({prefix}⊢ {g['target']})")
            return ", ".join(result) or "∅"

        for event in events:
            prior, later = event["before"], event["after"]
            if prior == later:
                continue
            refs = [f"[{numbers[n]}]" if not local and n in numbers else n
                    for local, n in event.get("using", [])]
            arrow = "↝" + ("{" + ", ".join(dict.fromkeys(refs)) + "}" if refs else "")
            edge = (judgments(prior), judgments(later), arrow)
            if edge[0] != edge[1] and edge not in seen:
                seen.add(edge)
                transitions.append(f"  {edge[0]} {arrow} {edge[1]}")
        if transitions:
            lines.extend(f"  {name} ≔ ({', '.join(ctx)})" for ctx, name in contexts.items())
            lines.extend(transitions)
        if terms or not transitions:
            lines.append(f"  {label} ≔ {row['term']}")
        blocks.append("\n".join(lines))
    if not blocks:
        raise ValueError("No theorem declarations with source positions were found.")
    if leaks:
        messages = "\n".join("Lean notation leak: " + diagnostic for diagnostic in leaks)
        if strict_notation:
            raise ValueError(messages)
        print("\n".join("warning: " + message for message in messages.splitlines()), file=sys.stderr)
    if evidence is not None:
        evidence.update(version=1, theorems=proof_evidence)
        if project_plan:
            project = data["projectProof"]
            evidence.update(target=project["target"], calls=project["calls"])
        if construction_evidence:
            evidence["constructions"] = construction_evidence
    return "\n\n".join(blocks) + "\n"
