"""Resolve checked proof calls within a conventional Lake package."""

from pathlib import Path

from premise_graph import check_premises, graph_report


def calls(graph):
    """Follow live proof and data edges. A let value is needed only via its binder."""
    proof = {n["id"]: n for n in graph["nodes"]}
    data = {n["id"]: n for n in graph["dataNodes"]}
    values = {}
    for path, node in proof.items():
        if node["kind"] == "let":
            values[node["binder"]["id"]] = path + "/value" if node["proofValue"] else node["dataValue"]
    for node in data.values():
        if node["kind"] == "let":
            values[node["binder"]["id"]] = node["children"].get("value")
    seen = set()
    pending = [graph["dataStatement"], "root"]
    while pending:
        path = pending.pop()
        if not path or path in seen:
            continue
        seen.add(path)
        node = proof.get(path) or data[path]
        if binding := node.get("binding"):
            pending.append(values.get(binding))
        if path in data:
            pending.append(node.get("source"))
            pending.extend(v for k, v in node.get("children", {}).items()
                           if k != "value" or node["kind"] != "let")
        elif node["kind"] in ("lambda", "let"):
            pending.extend([node["dataDomain"], path + "/body"])
        elif node["kind"] == "projection":
            pending.append(path + "/owner" if node["proofOwner"] else node["dataOwner"])
        else:
            if node.get("callee"):
                yield node
            pending.append(node.get("function"))
            pending.extend(a.get("source") or a.get("dataSource") for a in node["arguments"])


def local_source(project, module):
    parts = module.split(".")
    if any(not part or any(c in part for c in "/\\:") for part in parts):
        raise ValueError(f"Unsupported module path: {module}")
    path = Path(*parts)
    build = project / ".lake/build/lib/lean"
    source = project / path.with_suffix(".lean")
    artifact = build / path.with_suffix(".olean")
    if not artifact.is_file() and not source.is_file():
        return None
    if not source.resolve().is_relative_to(project) or not source.is_file():
        raise ValueError(f"Missing project source for {module}: {source}")
    if not artifact.is_file() or not artifact.resolve().is_relative_to(build.resolve()):
        raise ValueError(f"Missing local build for {module}. Build its Lake target first.")
    return source


def resolve(root, theorem, *, project=None, extract=None):
    """Build a dependency-first plan. Replaying a bundle never reads Lean files."""
    saved = root.get("projectProof")
    if project is None and saved is None:
        raise ValueError("Cross-file proofs require Lean source or a saved project proof.")
    if saved is not None:
        if not saved or not {"target", "modules", "externalModules", "calls"} <= saved.keys():
            raise ValueError("Incomplete saved project proof.")
        theorem = theorem or saved["target"]
    roots = [r for r in root["declarations"] if theorem in (r["name"], r["display"])]
    if len(roots) != 1:
        raise ValueError("Select one unambiguous project theorem.")
    target = roots[0]["name"]
    if saved and target != saved["target"]:
        raise ValueError("The saved project proof belongs to another theorem.")
    modules = {root["module"]: root}
    indices = {}
    active, ordered, edges, external = set(), {}, [], set()

    def lookup(module, name):
        if module not in modules:
            if saved:
                if module in saved["externalModules"]:
                    external.add(module)
                    return None
                if module not in saved["modules"]:
                    raise ValueError(f"Missing proof module in saved IR: {module}")
                child = saved["modules"][module]
            else:
                if module in external:
                    return None
                source = local_source(project, module)
                if source is None:
                    external.add(module)
                    return None
                child = extract(source, module)
            if child["module"] != module or child["lean"] != root["lean"]:
                raise ValueError(f"Module or Lean version mismatch for {module}")
            modules[module] = child
        if module not in indices:
            indices[module] = {r["name"]: r for r in modules[module]["declarations"]}
        row = indices[module].get(name)
        if not row or (row.get("source") or {}).get("module") != module:
            raise ValueError(f"Missing checked declaration {name} in {module}")
        return row

    def visit(module, row):
        name = row["name"]
        if name in active:
            raise ValueError(f"Recursive project proof dependency at {name}")
        if name in ordered:
            if ordered[name]["module"] != module:
                raise ValueError(f"Conflicting project declarations for {name}")
            return
        active.add(name)
        ir = modules[module]
        check_premises(ir, row)
        if not row.get("theoremTypeHash") or not row["premiseGraph"].get("checksDataProofs"):
            raise ValueError(f"Missing project type information for {name}. Re-extract the source.")
        for node in calls(row["premiseGraph"]):
            callee = node["callee"]
            if "theoremTypeHash" not in node:
                continue
            ref = ir["referenceInfo"].get(callee)
            if not ref or "module" not in ref:
                raise ValueError(f"Missing checked module for {callee} in {name}")
            owner = ref["module"] or module
            dep = lookup(owner, callee)
            if dep is None:
                continue
            if node["theoremTypeHash"] != dep.get("theoremTypeHash"):
                raise ValueError(f"Declaration type changed for {callee}. Rebuild the project.")
            visit(owner, dep)
            edges.append({"caller": name, "occurrence": node["id"], "callee": callee,
                          "module": owner, "source": dep["source"], "sha256": modules[owner]["sha256"]})
        active.remove(name)
        ordered[name] = ir

    visit(root["module"], roots[0])
    if saved:
        if saved["calls"] != edges or set(saved["modules"]) != set(modules) - {root["module"]}:
            raise ValueError("Saved project links disagree with the checked proof graphs.")
    else:
        root["projectProof"] = {"target": target, "calls": edges, "externalModules": sorted(external),
                                "modules": {k: v for k, v in modules.items() if v is not root}}
    return ordered


def project_graph(root, plan):
    report = {}
    for name, ir in plan.items():
        block = graph_report(ir, name)[name]
        report[name] = {**block, "module": ir["module"], "sha256": ir["sha256"], "calls": []}
    for edge in root["projectProof"]["calls"]:
        report[edge["caller"]]["calls"].append(edge)
    return report
