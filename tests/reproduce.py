"""Rebuild the preview in a temporary directory and compare the compiler output."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
PAIR = EX / "paired-proofs"
CLI = [sys.executable, "-X", "utf8", str(ROOT / "tools/compile_proof.py")]
STRICT = ["--strict-notation", "--github"]
COMPACT = [*STRICT, "--proof-detail", "compact"]


def run(*args, expected=0):
    result = subprocess.run([*CLI, *args], cwd=ROOT, capture_output=True,
                            encoding="utf-8", errors="replace")
    if result.returncode != expected:
        raise RuntimeError(f"{args}\n{result.stdout}\n{result.stderr}")
    return result.stderr


def same(path, reference):
    if path.read_text(encoding="utf-8") != reference.read_text(encoding="utf-8"):
        raise AssertionError(f"Unexpected output for {reference.name} in {reference.parent}")


def offline(tmp):
    sys.path.insert(0, str(ROOT / "tools"))
    from compile_proof import github_math
    sample = ("Example\n$$\n" + r"\begin{cases}\operatorname{test\,map}(x) & x\in\{a\} \\"
              + "\n" + r"0 & \text{otherwise}\end{cases}" + "\n$$\n")
    fenced = github_math(sample)
    assert fenced.count("\n") == sample.count("\n")
    assert r"\mathop{\mathrm{test\,map}}\nolimits(x)" in fenced
    assert r"\{a\}" + "\n" + r"\\ 0" in fenced
    assert fenced.startswith("Example\n```math\n") and fenced.endswith("\n```\n")
    assert github_math(fenced) == fenced
    project = EX / "standalone"
    saved = project / "Trail.json"
    for mode, name in [(STRICT, "compare.md"), (COMPACT, "compare-compact.md")]:
        run(saved, *mode, "--evidence", tmp / "links.json", "-o", tmp / name)
        same(tmp / name, project / name)
        links = json.loads((tmp / "links.json").read_bytes())
        assert len(links["calls"]) == 3 and len(links["theorems"]) == 3
    print("Reproduced both cross-file views offline.", flush=True)
    source = PAIR / "PairedProofs.json"
    output, evidence = tmp / "proof.md", tmp / "proof.json"
    run(source, *COMPACT, "--evidence", evidence, "-o", output)
    same(output, PAIR / "proof.md")
    doc = json.loads(evidence.read_bytes())
    plain = tmp / "plain.md"
    run(source, "--strict-notation", "--proof-detail", "compact",
        "--evidence", tmp / "plain.json", "-o", plain)
    assert plain.read_text(encoding="utf-8").startswith("**Theorem 1**\n\n$$\n")
    assert doc == json.loads((tmp / "plain.json").read_bytes())
    assert len(doc["theorems"]) == 2
    assert "F1.1" in output.read_text(encoding="utf-8")
    theorem = "PairedProofs.gcdByDivisibility"
    details = tmp / "report.json"
    for mode in ("--graph", "--methods"):
        run(source, theorem, mode, "-o", details)
        assert json.loads(details.read_bytes())[theorem]

    # Remove one real input of the root inference in a disposable copy.
    broken = tmp / "broken.json"
    data = json.loads(source.read_bytes())
    row = next(r for r in data["declarations"] if r["name"] == theorem)
    nodes = row["premiseGraph"]["nodes"]
    edge = next(a["source"] for n in nodes if n.get("callee") == "Nat.dvd_antisymm"
                for a in n["arguments"] if "source" in a)
    nodes[:] = [n for n in nodes if n["id"] != edge]
    broken.write_text(json.dumps(data), encoding="utf-8")
    run(broken, theorem, "--graph", "-o", details, expected=2)
    gaps = json.loads(details.read_bytes())[theorem]["gaps"]
    assert any(g["at"] == edge for g in gaps)
    assert edge in run(broken, theorem, "-o", output, expected=2)
    same(output, PAIR / "proof.md")
    print("Missing premise rejected", gaps[0])

    # Emulate a cache without the declaration inventory needed for strict layout.
    data = json.loads(source.read_bytes())
    del data["notationInfo"]
    broken.write_text(json.dumps(data), encoding="utf-8")
    assert "notation inventory" in run(broken, *STRICT, "-o", output, expected=2)
    same(output, PAIR / "proof.md")
    print("Missing notation inventory rejected. Offline checks passed.", flush=True)


def rebuild(tmp, project):
    standalone = EX / "standalone"
    subprocess.run(["lake", "build"], cwd=standalone, check=True)
    for group, name in [
        ("standalone", "Use"), ("school", "School"), ("paired-proofs", "PairedProofs"),
        ("constructions", "ConstructionUse"), ("case-analysis", "Series"),
        ("induction", "Power"),
    ]:
        folder = EX / group
        source = folder / (name + ".lean")
        opts = [] if group == "standalone" else ["--project", project]
        output = tmp / (name + ".md")
        evidence = tmp / (name + ".json")
        mode = STRICT if group == "school" else [*COMPACT, "--evidence", evidence]
        run(source, *opts, *mode, "-o", output)
        same(output, folder / "proof.md")
        assert "**Gap" not in output.read_text(encoding="utf-8")
        if group != "school":
            doc = json.loads(evidence.read_bytes())
            assert doc["theorems"]
            if group == "constructions":
                assert doc["constructions"]
        print("Reproduced", group, flush=True)

    replay = tmp / "Replay.lean"
    run(EX / "induction/Power.lean", "PairedProofs.powerTerm", "--project", project,
        *STRICT, "--induction-certificate", replay, "-o", tmp / "power.md")
    same(replay, EX / "induction/Replay.lean")
    limits = EX / "limitations/Limits.lean"
    error = run(limits, "Limits.stronger", "--project", standalone,
                "--induction-certificate", tmp / "unsupported.lean",
                "-o", tmp / "unsupported.md", expected=2)
    assert "outside the supported natural-number induction fragment" in error
    assert not (tmp / "unsupported.lean").exists()
    print("Induction replay passed. Unsupported replay rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="also rebuild from source using this checkout")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        offline(Path(work))
        if args.mathlib:
            rebuild(Path(work), args.mathlib.resolve())
