"""Audit the deductions that survived manuscript layout."""


def compound_arguments(row):
    graph = row.get("premiseGraph", {})
    nodes = {node["id"]: node for node in graph.get("nodes", [])}
    path = "root"
    while path in nodes and nodes[path]["kind"] in {"lambda", "let"}:
        path += "/body"
    node = nodes.get(path, {})
    if node.get("callee") in {"Iff.intro", "And.intro"}:
        return node["callee"], [arg for arg in node["arguments"] if "source" in arg]
    return None, []


def compound_premises(row):
    return [arg["sourceType"] for arg in compound_arguments(row)[1]]


def coverage_gaps(row, visible, reasons, hypotheses, splits, compare):
    """Resolve printed facts from their premises, with branch-local hypotheses."""
    memo = {}
    active = set()

    def supported(scope, formula):
        key = (scope, compare(formula))
        if key in memo:
            return memo[key]
        if key in active:
            return False
        active.add(key)
        ok = key[1] in hypotheses.get(scope, ())
        parent_scopes = (context for context, fact in visible if fact == key[1]
                         and set(context) <= set(scope))
        if not ok:
            ok = any(all(supported(context, premise) for premise in needed)
                     for context in parent_scopes
                     for needed in reasons.get((context, key[1]), ()))
        if not ok:
            ok = any(all(supported(branch_scope, goal) for branch_scope, goal, _ in branches)
                     for parent, branches in splits if parent == key)
        active.remove(key)
        # A negative result can be caused by the current traversal's active path.
        if ok:
            memo[key] = ok
        return ok

    gaps = []
    for _, branches in splits:
        for scope, goal, label in branches:
            if not supported(scope, goal):
                gaps.append((label, goal))
    body = row["mathType"]["body"]
    premises = compound_premises(row)
    if premises:
        for i, premise in enumerate(premises, 1):
            if not supported((), premise):
                gaps.append((f"Expected component {i}", premise))
    elif not supported((), body):
        gaps.append(("Main conclusion", body))
    return list(dict.fromkeys(gaps))
