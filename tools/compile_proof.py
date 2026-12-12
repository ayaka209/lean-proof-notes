"""Compile Lean source or saved IR to mathematical notation."""

import argparse
import json
import re
from pathlib import Path
import subprocess
import tempfile

import symbols
from proof_ir import method_report
from premise_graph import graph_report
from project_proof import project_graph, resolve
from induction import certificate, project_induction
from type_names import load_type_names
from operator_layouts import load_operator_layouts


def write_text(output, text):
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=output.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(text)
    try:
        tmp.replace(output)
    finally:
        tmp.unlink(missing_ok=True)


def github_math(manuscript):
    """Adapt display blocks without changing evidence line numbers."""
    def fence(match):
        # Markdown can consume TeX punctuation escapes outside fenced blocks.
        # GitHub also escapes a trailing backslash, even inside a math fence.
        tex = re.sub(r"[ \t]*\\\\\n", r"\n\\\\ ", match.group(1))
        # Preserve operator spacing using macros accepted by GitHub.
        tex = re.sub(r"\\operatorname\{([^{}]*)\}",
                     r"\\mathop{\\mathrm{\1}}\\nolimits", tex)
        return "```math\n" + tex + "\n```"

    return re.sub(r"^\$\$\n(.*?)\n\$\$$", fence, manuscript, flags=re.M | re.S)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path, help="Lean source or saved IR")
    parser.add_argument("theorem", nargs="?")
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--save-ir", type=Path)
    parser.add_argument("--terms", action="store_true")
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--module")
    parser.add_argument("--project", type=Path, help="Lean project root")
    parser.add_argument("--follow-project", action="store_true",
                        help="include the proofs of reachable theorems from this Lake project")
    parser.add_argument("--methods", action="store_true", help="export method evidence from the proof IR")
    parser.add_argument("--graph", action="store_true", help="inspect the premise graph already included in the IR")
    parser.add_argument("--expand-simp", action="store_true", help="show captured steps inside simplification blocks")
    parser.add_argument("--proof-detail", choices=("full", "compact"), default="full",
                        help="choose the default manuscript or a compact view of a checked proof block")
    parser.add_argument("--induction-certificate", type=Path, metavar="FILE",
                        help="recheck the displayed natural-number induction in Lean and save the certificate")
    parser.add_argument("--strict-notation", action="store_true",
                        help="require a current notation inventory and fail if Lean notation reaches the manuscript")
    parser.add_argument("--type-names", type=Path, metavar="FILE",
                        help="extend mathematical type names with a JSON file keyed by Lean declaration")
    parser.add_argument("--operator-layouts", type=Path, metavar="FILE",
                        help="apply mathematical operator layouts from a JSON file keyed by Lean declaration")
    parser.add_argument("--evidence", type=Path, metavar="FILE",
                        help="require a closed graph-based manuscript and map its proof lines to evidence in JSON")
    parser.add_argument("--structure-docs", action="store_true",
                        help="extract imported structure documentation for experimental mathematical labels")
    parser.add_argument("--github", action="store_true",
                        help="render display formulas in GitHub Markdown math fences")
    args = parser.parse_args()
    if args.github and (args.graph or args.methods or args.trace or args.terms):
        parser.error("--github requires a mathematical manuscript")
    if args.output.resolve() == args.ir.resolve() or (
        args.save_ir and args.save_ir.resolve() in {args.ir.resolve(), args.output.resolve()}
    ):
        parser.error("use distinct input, output and IR paths")
    if args.graph and (args.methods or args.trace or args.terms):
        parser.error("--graph requires a separate output from methods and trace views")
    if args.methods and (args.trace or args.terms):
        parser.error("--methods and trace views are distinct output formats")
    if args.structure_docs and args.ir.suffix != ".lean":
        parser.error("--structure-docs requires Lean source")
    for option, path in (("--type-names", args.type_names), ("--operator-layouts", args.operator_layouts)):
        if not path:
            continue
        if args.graph or args.methods or args.trace or args.terms:
            parser.error(f"{option} requires a mathematical manuscript output")
        outputs = (args.output, args.save_ir, args.evidence, args.induction_certificate)
        if path.resolve() in {output.resolve() for output in outputs if output}:
            parser.error(f"use a separate file for {option}")
    compact = args.proof_detail == "compact"
    if compact and (args.graph or args.methods or args.trace or args.terms or args.induction_certificate):
        parser.error("--proof-detail compact requires a mathematical manuscript without an induction certificate")
    evidence = None
    if args.evidence:
        if args.graph or args.methods or args.trace or args.terms or args.induction_certificate:
            parser.error("--evidence requires a mathematical manuscript output")
        if args.evidence.resolve() in {p.resolve() for p in (args.ir, args.output, args.save_ir) if p}:
            parser.error("use a separate path for proof evidence")
        evidence = {}
    if args.induction_certificate:
        if args.ir.suffix != ".lean" or not args.theorem or args.graph or args.methods or args.trace or args.terms:
            parser.error("--induction-certificate requires a Lean source and a single theorem manuscript")
        used = [args.ir, args.output] + ([args.save_ir] if args.save_ir else [])
        if args.induction_certificate.resolve() in {path.resolve() for path in used}:
            parser.error("use a separate path for the induction certificate")
    try:
        type_names = load_type_names(args.type_names) if args.type_names else None
        operator_layouts = load_operator_layouts(args.operator_layouts) if args.operator_layouts else None
        ir = symbols.load(args.ir, args.module, args.project, structure_docs=args.structure_docs)
        plan = None
        if args.follow_project or "projectProof" in ir:
            if args.methods or args.trace or args.terms or args.induction_certificate:
                raise ValueError("Project proofs support manuscripts and premise graphs only.")
            if args.ir.suffix == ".lean":
                project = symbols.source_project(args.ir, args.project)
                def extract(source, module):
                    return symbols.extract(source, module, project, structure_docs=args.structure_docs)
                plan = resolve(ir, args.theorem, project=project, extract=extract)
            else:
                plan = resolve(ir, args.theorem)
        if args.graph:
            report = project_graph(ir, plan) if plan else graph_report(ir, args.theorem)
            text = json.dumps(report, ensure_ascii=False, indent=2)
        elif args.methods:
            text = json.dumps(method_report(ir, args.theorem), ensure_ascii=False, indent=2)
        else:
            text = symbols.render(ir, args.theorem, args.terms, args.trace,
                                  fold_simp=not args.expand_simp, strict_notation=args.strict_notation,
                                  evidence=evidence, compact=compact, type_names=type_names,
                                  operator_layouts=operator_layouts, project_plan=plan)
        if args.induction_certificate:
            row = next(r for r in ir["declarations"] if args.theorem in (r["name"], r["display"]))
            plan = project_induction(row, not args.expand_simp)
            if plan is None:
                raise ValueError("the selected proof is outside the supported natural-number induction fragment")
            replay = certificate(plan, ir["imports"])
            with tempfile.TemporaryDirectory() as tmp:
                source = Path(tmp) / "InductionCertificate.lean"
                source.write_text(replay, encoding="utf-8")
                project = symbols.source_project(args.ir, args.project)
                result = subprocess.run(symbols.lean_command(project, str(source)), cwd=project)
                if result.returncode:
                    raise ValueError("Lean rejected the induction certificate")
            write_text(args.induction_certificate, replay)
    except ValueError as exc:
        parser.exit(2, f"{exc}\n")
    if args.save_ir:
        write_text(args.save_ir, json.dumps(ir, ensure_ascii=False))
    write_text(args.output, github_math(text) if args.github else text)
    if evidence is not None:
        write_text(args.evidence, json.dumps(evidence, ensure_ascii=False, indent=2) + "\n")
    if args.graph and any(row["gaps"] for row in report.values()):
        parser.exit(2, "premise graph contains gaps; see the output report\n")


if __name__ == "__main__":
    main()
