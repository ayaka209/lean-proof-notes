"""Versioned proof blocks. An observation is evidence, a goal in it is an obligation."""

import csv
import json
from pathlib import Path
from premise_graph import application_methods, check_premises, direct_method


with Path(__file__).with_name("methods.tsv").open(encoding="utf-8", newline="") as f:
    CATALOG = {r["id"]: r for r in csv.DictReader(f, delimiter="\t")}


GOAL_METHODS = {
    "apply": "backward_reasoning",
    "unfold": "unfolding",
    "generalize": "generalization",
    "have": "cut",
    "interval_cases": "exhaustion",
    "wlog": "without_loss",
    "wlog!": "without_loss",
    "linear_combination": "linear_combination",
    "decide": "decision_procedure",
}


def operations(event):
    before, after = event["before"], event["after"]
    old = {g["id"] for g in before}
    fresh = [g["id"] for g in after if g["id"] not in old]
    if not fresh:
        fresh = list(dict.fromkeys(g["id"] for g in event.get("branchGoals", [])))
    token = event.get("token", "")
    result = []
    def add(kind, **evidence):
        if kind not in CATALOG:
            raise ValueError(f"unknown method {kind}")
        result.append({"kind": kind, **evidence})
    if before != after:
        if token in {"by_cases", "by_cases!", "cases", "rcases", "split_ifs"} and len(fresh) >= 2:
            add("case_split", branches=fresh)
        elif token == "induction" and fresh:
            add("induction", branches=fresh)
        elif token in {"rw", "rewrite", "erw", "subst", "subst_vars"}:
            used = {n for local,n in event.get("using", []) if local}
            equations = [b["type"] for g in before for b in g.get("binders", [])
                         if b["name"] in used and b["kind"] == "hyp"]
            add("substitution", syntax=event["syntaxKind"], premises=equations)
        elif token == "constructor" and len(fresh) >= 2:
            add("goal_decomposition", branches=fresh)
        elif token in {"intro", "intros", "rintro"}:
            add("introduction", syntax=event["syntaxKind"])
        elif token in {"by_contra", "by_contra!"}:
            add("contradiction", syntax=event["syntaxKind"])
        elif token == "calc":
            add("calculation", syntax=event["syntaxKind"])
        elif token == "rfl" and not after:
            add("reflexivity", syntax=event["syntaxKind"])
        if token in GOAL_METHODS and (fresh or event["facts"]):
            add(GOAL_METHODS[token], syntax=event["syntaxKind"], branches=fresh)
    for i, fact in enumerate(event["facts"]):
        if (fact["kind"] == "proved" and fact.get("relation") == "Eq"
                and event.get("syntaxKind") == "Mathlib.Tactic.RingNF.ring"
                and len(before) == 1 and not after and fact["formula"] == before[0]["target"]):
            add("normalization", fact=i, syntax=event["syntaxKind"])
        elif fact["kind"] == "deduction":
            add(fact["method"], fact=i)
        elif fact["kind"] == "witness":
            add("exists_elimination", fact=i)
        elif fact["kind"] == "cited":
            add("citation", fact=i)
    return result


def lower(data):
    version = data.get("format")
    if version in {"lean-proof-ir-2", "lean-proof-ir-3"}:
        return data
    if version not in {"lean-symbols-1", "lean-symbols-2"}:
        raise ValueError("unsupported proof IR")
    for row in data["declarations"]:
        nodes = []
        goals, goal_ids = [], {}
        def intern_goal(goal):
            snapshot = {k: goal[k] for k in ("id", "target", "binders") if k in goal}
            key = json.dumps(snapshot, sort_keys=True, ensure_ascii=False)
            if key not in goal_ids:
                goal_ids[key] = len(goals)
                goals.append(snapshot)
            return goal_ids[key]
        term = row.pop("termStep", None)
        indices = [i for i,s in enumerate(data["steps"]) if row["start"] <= s["span"]["startByte"]
                   and s["span"]["endByte"] <= row["end"]]
        if term and not any(any(f["kind"] == "deduction" for f in data["steps"][i].get("facts", []))
                            for i in indices):
            term["span"] = {"startByte": row["start"], "endByte": row["end"]}
            indices.append(len(data["steps"]))
            data["steps"].append(term)
        for i in indices:
            s = data["steps"][i]
            s.setdefault("facts", [])
            methods = operations(s)
            if not methods and not s["facts"] and s["before"] == s["after"]:
                continue
            nodes.append({"event": i, "span": s["span"], "methods": methods, "facts": s["facts"],
                          "token": s.get("token", ""), "using": s.get("using", []),
                          "inputs": [intern_goal(g) for g in s["before"]],
                          "outputs": [intern_goal(g) for g in s["after"]],
                          "branchGoals": list(dict.fromkeys(intern_goal(g) for g in s.get("branchGoals", [])))})
        row["proof"] = nodes
        row["goals"] = goals
    data["format"] = "lean-proof-ir-3" if version == "lean-symbols-2" else "lean-proof-ir-2"
    return data


def proof_events(row):
    for node in row["proof"]:
        yield {**node, "before": [row["goals"][i] for i in node["inputs"]],
               "after": [row["goals"][i] for i in node["outputs"]],
               "entries": [row["goals"][i] for i in node["branchGoals"]]}


def method_report(data, theorem):
    rows = [r for r in data["declarations"] if not theorem or theorem in (r["name"], r["display"])]
    if not rows or theorem and len(rows) != 1:
        raise ValueError("missing or ambiguous theorem")
    report = {}
    for row in rows:
        check_premises(data, row)
        items = []
        for e in proof_events(row):
            for m in e["methods"]:
                item = {**m, "event": e["event"], "span": e["span"]}
                if "fact" in m:
                    item["evidence"] = e["facts"][m["fact"]]
                if "branches" in m:
                    item["goals"] = [g for g in e["after"] + e["entries"] if g["id"] in m["branches"]]
                    if m["kind"] in GOAL_METHODS.values():
                        item["before"] = e["before"]
                        item["facts"] = e["facts"]
                items.append(item)
        if graph := row.get("premiseGraph"):
            items.extend(application_methods(graph))
            items.extend(direct_method(graph))
        report[row["name"]] = items
    return report
