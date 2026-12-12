"""Check cross-file composition on a small Lake package, including offline replay."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from project_proof import resolve

PROJECT = ROOT / "examples/standalone"
CLI = [sys.executable, "-B", "-X", "utf8", str(ROOT / "tools/compile_proof.py")]
CASES = {
    "compare": ["Bounds.extend", "Chain.extend", "Trail.compare"],
    "byCases": ["Bounds.extend", "Trail.byCases"],
    "endpoints": ["SourceText.endpoints", "Trail.endpoints"],
    "result": ["Bounds.extend", "Chain.extend", "Trail.compare", "Trail.result"],
}


def reject(data, reason):
    try:
        resolve(data, None)
    except ValueError as error:
        assert reason in str(error), error
    else:
        raise AssertionError(reason)


def check(name, output):
    target = "Trail." + name
    manuscript = output / (name + ".md")
    evidence = output / (name + ".evidence.json")
    cache = output / (name + ".ir.json")
    graph = output / (name + ".graph.json")
    flags = ["--github", "--strict-notation", "--evidence", evidence]
    subprocess.run([*CLI, PROJECT / "Trail.lean", target, "--follow-project", *flags,
                    "--save-ir", cache, "-o", manuscript], check=True)
    original = manuscript.read_bytes()
    article = original.decode().splitlines()
    records = json.loads(evidence.read_bytes())
    assert list(records["theorems"]) == CASES[name]
    assert records["target"] == target
    for index, row in enumerate(records["theorems"].values(), 1):
        assert row["number"] == index and row["source"]["line"] > 0
        assert article[row["theoremLine"] - 1].startswith(f"**Theorem {index}**")
    for i in range(1, len(CASES[name])):
        assert f"[{i}]" in original.decode()
    subprocess.run([*CLI, cache, "--graph", "-o", graph], check=True)
    report = json.loads(graph.read_bytes())
    assert list(report) == CASES[name]
    for call in records["calls"]:
        parent = report[call["caller"]]
        assert call in parent["calls"]
        assert any(n["id"] == call["occurrence"] and n.get("callee") == call["callee"]
                   for n in parent["nodes"])
        assert report[call["callee"]]["module"] == call["module"]
    with tempfile.TemporaryDirectory() as tmp:
        replay = Path(tmp) / "offline.md"
        subprocess.run([*CLI, cache, *flags, "-o", replay], cwd=tmp, check=True)
        assert original == replay.read_bytes() and records == json.loads(evidence.read_bytes())
    if name == "compare":
        assert len(report["Chain.extend"]["calls"]) == 2
        explicit = output / "explicit-full.md"
        compact = output / "compare-compact.md"
        subprocess.run([*CLI, cache, "--proof-detail", "full", "--strict-notation", "--github", "-o", explicit], check=True)
        subprocess.run([*CLI, cache, "--proof-detail", "compact", "--strict-notation", "--github", "-o", compact], check=True)
        assert original == explicit.read_bytes() and original != compact.read_bytes()
        for path in (manuscript, compact):
            assert path.read_text(encoding="utf8") == (PROJECT / path.name).read_text(encoding="utf8")
        data = json.loads(cache.read_bytes())
        missing = deepcopy(data)
        del missing["projectProof"]["modules"]["SourceText.Bounds"]
        reject(missing, "Missing proof module")
        stale = deepcopy(data)
        original_row = next(r for r in stale["declarations"] if r["name"] == target)
        call = next(n for n in original_row["premiseGraph"]["nodes"] if n.get("callee") == "Chain.extend")
        call["theoremTypeHash"] = "changed"
        unknown = deepcopy(data)
        del unknown["referenceInfo"]["Chain.extend"]
        reject(unknown, "Missing checked module")
        reject(stale, "Declaration type changed")
        data["projectProof"]["calls"][0]["occurrence"] = "wrong"
        reject(data, "links disagree")
    if name == "byCases":
        assert "**Case 1.**" in article and "**Case 2.**" in article
        root, first, second = records["theorems"][target]["scopes"]
        assert "a < b" not in root["assumptions"].values()
        assert list(first["assumptions"].values()) == ["a < b"]
        assert list(second["assumptions"].values()) == ["a < c"]
        edge, = report[target]["calls"]
        assert any(edge["occurrence"] in s["graphOccurrences"] for s in first["steps"])
    if name == "result":
        edge, = report[target]["calls"]
        assert edge["callee"] == "Trail.compare" and edge["module"] == "Trail"
    print(target, "passed", flush=True)


if __name__ == "__main__":
    subprocess.run(["lake", "build"], cwd=PROJECT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for case in CASES:
            check(case, Path(tmp))
