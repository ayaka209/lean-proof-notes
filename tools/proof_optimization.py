"""Share identical checked deductions between sibling subproofs."""

from local_proof import check_block


def share_deductions(graph, steps, origins, target, assumptions, compare, scopes, entries):
    """Move a common prefix only if its checked inputs exist in the parent.

    The original block has already passed check_block. Retain the graph paths of
    both copies and check the projected block again, including its premise edges.
    Old IR has no expression identities and therefore never licenses a move.
    """
    nodes = {node["id"]: node for node in graph["nodes"]}
    outer = set()
    path = "root"
    while nodes.get(path, {}).get("kind") == "lambda" and path != (graph.get("statementBoundary") or {}).get("source"):
        outer.add(nodes[path]["binder"]["id"])
        path += "/body"

    replacements = {}
    moves = {}
    new_origins = {}

    def common_prefix(left, right, available):
        shared = []
        for first, second in zip(left[4][:-1], right[4][:-1]):
            if first[0] != "application" or first != second:
                break
            paths = origins[id(first)][1] + origins[id(second)][1]
            if len(paths) != 2 or paths[0] == paths[1]:
                break
            a, b = (nodes[path] for path in paths)
            if (not a.get("proofIdentity") or a["proofIdentity"] != b.get("proofIdentity")
                    or a.get("freeBindings") != b.get("freeBindings")
                    or "freeBindings" not in a or not set(a["freeBindings"]) <= available
                    or a.get("callee") != first[2] or a["result"] != first[1]):
                break
            shared.append(first)
            replacements[id(second)] = id(first)
            new_origins[id(first)] = first, paths
            moves[id(first)] = [entries[id(step)]["id"] for step in (first, second)]
        return shared

    def rewrite(items, available):
        result = []
        i = 0
        while i < len(items):
            left = items[i]
            if left[0] != "subproof":
                result.append(left)
                i += 1
                continue
            right = items[i + 1] if i + 1 < len(items) else None
            shared = common_prefix(left, right, available) if right and right[0] == "subproof" else []
            result.extend(shared)
            for block in (left, right) if shared else (left,):
                local = available | {binder["id"] for binder in block[2]}
                body = rewrite(block[4][len(shared):], local)
                if shared or body != block[4]:
                    updated = (*block[:4], body)
                    replacements[id(block)] = id(updated)
                    new_origins[id(updated)] = updated, origins[id(block)][1]
                    result.append(updated)
                else:
                    result.append(block)
                i += 1
        return result

    optimized = rewrite(steps, outer)
    if not moves:
        return steps, scopes, entries
    new_scopes, new_entries = [], {}
    try:
        check_block(target, optimized, assumptions, compare=compare, evidence=(new_scopes, new_entries))
    except ValueError:
        return steps, scopes, entries

    # Re-numbering a scope must not change which fact discharges a premise,
    # even if a local hypothesis happens to have the same printed formula.
    links = {entry["id"]: new_entries[replacements.get(key, key)]["id"] for key, entry in entries.items()}
    for before, after in zip(scopes, new_scopes, strict=True):
        links.update(zip(before["assumptions"], after["assumptions"], strict=True))
        if links[before["establishedBy"]] != after["establishedBy"]:
            return steps, scopes, entries
    for key, original in entries.items():
        current = new_entries[replacements.get(key, key)]
        if [links[p["establishedBy"]] for p in original["premises"]] != [
                p["establishedBy"] for p in current["premises"]]:
            return steps, scopes, entries
    origins.update(new_origins)
    for key, sources in moves.items():
        new_entries[key]["sharedFrom"] = sources
    return optimized, new_scopes, new_entries
