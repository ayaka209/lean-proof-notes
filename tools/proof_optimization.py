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
                    or b.get("callee") != first[2] or b.get("result") != first[1]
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


def shared_closed_facts(source, scopes, entries, origins, numbers):
    """Plan a common display for repeated closed calculations.

    Result indices are Lean expression identities within this theorem. Require
    closure of the proof as well as its entire projected premise chain. Keep
    branch goals, project calls and any unverified conversions in place.
    """
    goals = {scope["establishedBy"] for scope in scopes}
    closed, rules, groups = {}, {}, {}
    closed_results, routes = {}, {}
    for key, entry in entries.items():
        sid = entry["id"]
        item, paths = origins[key]
        step = item[3] if item[0] == "uses_data" else item
        if sid in goals or not paths or step[0] not in {"application", "infer", "conversion"}:
            continue
        deps = [p["establishedBy"] for p in entry["premises"]]
        if any(d not in closed for d in deps):
            continue
        node = source.nodes.get(paths[0], {})
        if node.get("freeBindings") != [] or not node.get("proofIdentity"):
            continue
        direct = (step[2],) if step[0] == "application" else step[3] if step[0] == "infer" else ()
        if any(rule in numbers for rule in direct):
            continue
        index = node.get("resultExpression")
        if step[1] != node["result"]:
            expected, index = source.expected.get(paths[0], (None, None))
            if step[0] != "conversion" or expected != step[1]:
                continue
        if type(index) is not int or not 0 <= index < len(source.results):
            continue
        # A closed proof may be converted to a type mentioning a local
        # variable. Never move that target outside its original context.
        if index not in closed_results:
            tree = source.results[index]
            bound = {n["binder"]["id"] for n in tree if "binder" in n}
            closed_results[index] = all(n["binding"] in bound for n in tree if "binding" in n)
        if not closed_results[index]:
            continue
        # Intern ordered routes so a diamond does not expand recursively.
        # A data slot records where this proof was checked against the
        # expected type. It is not itself another proof occurrence.
        proof_paths = paths
        if (step[0] == "conversion" and len(paths) == 2 and paths[0] == paths[1] + "/proof"
                and paths[1] not in source.nodes and source.expected.get(paths[0]) == (step[1], index)):
            proof_paths = paths[:1]
        route = tuple(source.nodes.get(path, {}) for path in proof_paths)
        if any(not n.get("proofIdentity") or n.get("freeBindings") != [] for n in route):
            continue
        signature = (index, step[1], step[0], tuple(direct),
                     tuple(n["proofIdentity"] for n in route), tuple(closed[d] for d in deps))
        identity = routes.setdefault(signature, len(routes))
        closed[sid] = identity
        groups.setdefault(identity, []).append(key)
        rules[sid] = frozenset(direct).union(*(rules[d] for d in deps))

    # Summarize only repeated results leaving the closed subgraph. Private
    # intermediates are absorbed only when every consumer is absorbed too.
    boundary = {p["establishedBy"] for e in entries.values() if e["id"] not in closed
                for p in e["premises"] if p["establishedBy"] in closed}
    # Repeated data obligations can be terminal occurrences: a projected
    # consumer may refer to only one of several proofs of the same formula.
    # Keep each terminal route, sharing only its exact duplicates.
    consumed = {p["establishedBy"] for e in entries.values() for p in e["premises"]}
    boundary.update(closed.keys() - consumed)
    exported = {closed[s] for s in boundary}
    aliases, representatives = {}, {}
    for identity, keys in groups.items():
        if identity not in exported or len(keys) < 2:
            continue
        first = entries[keys[0]]["id"]
        representatives[keys[0]] = rules[first]
        for k in keys:
            aliases[entries[k]["id"]] = first
    hidden = set(aliases)
    absorbed_inputs = set()
    needed = set(boundary) - hidden
    for entry in reversed(list(entries.values())):
        sid = entry["id"]
        if sid not in closed:
            continue
        if sid in hidden or sid in absorbed_inputs and sid not in needed:
            hidden.add(sid)
            absorbed_inputs.update(p["establishedBy"] for p in entry["premises"])
        else:
            needed.update(p["establishedBy"] for p in entry["premises"])
    return representatives, aliases, hidden


def scalar_relation(term):
    """Only index citations for pure arithmetic on atoms, never general maps or binders."""
    def scalar(e):
        return not e.args or (e.op in {"+", "-", "negative", "*", "/", "^", "embedding"}
                              and all(scalar(x) for x in e.args))
    return term.op in {"=", "≤", "<", ">", "≥"} and all(scalar(x) for x in term.args)


def calculation_chains(scopes, entries, origins, numbers, source, notation, shared, protected):
    """Collapse private edges, not ranges of lines. A join stays visible."""
    from proof_expr import Unsupported

    keys = {s["id"]: k for k, s in entries.items()}
    by_id = {s["id"]: s for s in entries.values()}
    goals = {s["establishedBy"] for s in scopes}
    consumers = {}
    for sid, record in by_id.items():
        for p in record["premises"]:
            consumers.setdefault(p["establishedBy"], set()).add(sid)

    def arithmetic(term):
        # Do not classify an integral or function equality by the presence
        # of a sum buried somewhere inside a binder or an argument.
        return any(side.op in {"+", "-", "negative", "*", "/", "^"} for side in term.args)

    _, aliases, absorbed = shared
    candidates, scalar = {}, set()
    for key, record in entries.items():
        sid = record["id"]
        if sid in absorbed or sid in aliases or key in protected or record.get("relationChain"):
            continue
        item = origins[key][0]
        step = item[3] if item[0] == "uses_data" else item
        if step[0] not in {"application", "infer"}:
            continue
        rules = (step[2],) if step[0] == "application" else step[3]
        if any(rule in numbers for rule in rules):
            continue
        try:
            tree, path, _, _ = source.resolve(sid, step[1], by_id, record)
            term = tree.expression(path, notation)
        except Unsupported:
            continue
        inputs = {p["establishedBy"] for p in record["premises"]} - aliases.keys()
        if term.op in {"=", "≤", "<", ">", "≥"} and arithmetic(term):
            kind = "calculation"
            if scalar_relation(term):
                scalar.add(sid)
        elif (term.op == "∧" and step[0] == "application" and len(inputs) == 2
              and len([a for a in step[3] if a[0] == "premise"]) == 2):
            kind = "conjunction"
        else:
            continue
        candidates[sid] = kind, rules, inputs

    plans = {}
    for scope in scopes:
        pending = {}
        for s in scope["steps"]:
            sid = s["id"]
            if sid not in candidates:
                if s["branches"] or s["kind"] == "define":
                    pending.clear()
                continue
            kind, rules, deps = candidates[sid]
            inputs, chain, cited = [], [], set(rules)
            for p in s["premises"]:
                ref = p["establishedBy"]
                if ref in pending and candidates[ref][0] == kind:
                    facts, prior, labels = pending[ref]
                    inputs.extend(facts)
                    chain.extend(prior)
                    cited.update(labels)
                else:
                    inputs.append(p)
            chain.append(sid)
            # Never merge different bindings of the same surface formula.
            distinct = {p["formula"]: p for p in inputs}
            if any(distinct[p["formula"]]["establishedBy"] != p["establishedBy"]
                   and aliases.get(distinct[p["formula"]]["establishedBy"], distinct[p["formula"]]["establishedBy"])
                   != aliases.get(p["establishedBy"], p["establishedBy"]) for p in inputs):
                continue
            inputs = list(distinct.values())
            if len(chain) > 1:
                for prev in chain[:-1]:
                    plans.pop(keys[prev], None)
                plans[keys[sid]] = (kind, inputs, list(dict.fromkeys(chain)), cited)
            if (sid not in goals and len(consumers.get(sid, ())) == 1
                    and (kind == "conjunction" or len(deps) <= 1)):
                pending[sid] = inputs, chain, cited

    # If the only use of the assembled conjunction is the final witness,
    # cite its individual facts there instead of printing the whole goal again.
    for key, (kind, inputs, chain, rules) in list(plans.items()):
        if kind != "conjunction" or len(consumers.get(chain[-1], ())) != 1:
            continue
        end, = consumers[chain[-1]]
        if end not in goals or by_id[end]["kind"] != "witness" or end.rpartition("/")[0] != chain[-1].rpartition("/")[0]:
            continue
        rest = [p for p in by_id[end]["premises"] if p["establishedBy"] != chain[-1]]
        combined = {p["formula"]: p for p in inputs + rest}
        if any(p["establishedBy"] != combined[p["formula"]]["establishedBy"] for p in inputs + rest):
            continue
        del plans[key]
        plans[keys[end]] = ("witness", list(combined.values()), chain + [end], rules)

    for key, (kind, inputs, chain, rules) in plans.items():
        end = entries[key]
        end["calculation"] = {"kind": kind, "steps": chain, "inputs": inputs, "rules": sorted(rules),
                              "indexRules": len(rules) >= 3 and scalar.issuperset(chain)}
        for prev in chain[:-1]:
            by_id[prev]["combinedInto"] = end["id"]
            absorbed.add(prev)


def common_local_facts(source, scopes, entries, origins, shared, protected, numbers):
    """Find equivalent uses inside separate subproofs, even far from their starts."""
    from proof_expr import Unsupported

    _, aliases, hidden = shared
    by_id = {s["id"]: s for s in entries.values()}
    keys = {s["id"]: k for k, s in entries.items()}
    blocks = {s["id"]: s for s in scopes}
    binders = {b["id"]: path for path, b in source.binders.items()}
    before = {}
    for parent in scopes:
        available = set(parent["assumptions"])
        seen = {}
        for owner in parent["steps"]:
            if owner["kind"] != "subproof" or len(owner["branches"]) != 1:
                available.add(owner["id"])
                continue
            anchor = owner["graphOccurrences"][0]
            block = blocks[owner["branches"][0]]
            for s in block["steps"]:
                sid = s["id"]
                if (sid in hidden or sid == block["establishedBy"] or keys[sid] in protected
                        or s["kind"] not in {"application", "infer", "conversion"} or s.get("relationChain")):
                    continue
                item = origins[keys[sid]][0]
                core = item[3] if item[0] == "uses_data" else item
                rules = (core[2],) if core[0] == "application" else core[3] if core[0] == "infer" else ()
                if any(rule in numbers for rule in rules):
                    continue
                deps = tuple((aliases.get(p["establishedBy"], p["establishedBy"]), p["formula"])
                                 for p in s["premises"])
                if not deps or any(d not in available and not (d in hidden and d in aliases) for d, _ in deps):
                    continue
                if len(s["graphOccurrences"]) != 1:
                    continue
                node = source.nodes.get(s["graphOccurrences"][0], {})
                identity = node.get("proofIdentity")
                free = node.get("freeBindings")
                if not identity and core[0] == "conversion" and node.get("binding") and not node.get("arguments"):
                    identity = node["binding"]
                    free = [identity]
                if not identity or free is None:
                    continue
                try:
                    tree, path, _, index = source.resolve(sid, core[1], by_id, s)
                except Unsupported:
                    continue
                if index is None:
                    continue
                bound = {n["binder"]["id"] for n in tree.nodes.values() if "binder" in n}
                used = set(free) | ({n["binding"] for n in tree.nodes.values() if "binding" in n} - bound)
                if any(b not in binders or not anchor.startswith(binders[b] + "/body/") for b in used):
                    continue
                token = core[0], identity, index, path, core[1], deps, tuple(rules)
                first, at = seen.setdefault(token, (sid, owner["id"]))
                if first == sid or at == owner["id"] and first not in aliases:
                    continue
                if first not in aliases:
                    before.setdefault(at, []).append(origins[keys[first]][0])
                    by_id[first]["displayBefore"] = at
                    aliases[first] = first
                aliases[sid] = first
                s["sharedFact"] = first
            available.add(owner["id"])
    return before


def mark_refutations(source, scopes, entries, origins, numbers, notation, *, compact):
    """Recognize a proof of a negation by its checked lambda and dependency slice."""
    from proof_expr import Unsupported

    blocks = {scope["id"]: scope for scope in scopes}
    keys = {s["id"]: k for k, s in entries.items()}
    by_id = {s["id"]: s for s in entries.values()}
    users = {}
    for s in entries.values():
        for p in s["premises"]:
            users.setdefault(p["establishedBy"], set()).add(s["id"])

    for parent in entries.values():
        if parent["kind"] != "subproof" or len(parent["branches"]) != 1:
            continue
        branch = blocks[parent["branches"][0]]
        if len(branch["assumptions"]) != 1 or not branch["steps"]:
            continue
        assumption, = branch["assumptions"]
        end = branch["steps"][-1]
        if end["id"] != branch["establishedBy"] or end["kind"] not in {"application", "infer"}:
            continue
        path = parent["graphOccurrences"][0]
        node = source.nodes.get(path, {})
        if (node.get("kind") != "lambda" or node["binder"]["kind"] != "hyp"
                or node["binder"]["type"] != branch["assumptions"][assumption]
                or not (end["graphOccurrences"][0] + "/").startswith(path + "/body/")):
            continue
        try:
            tree, root, _, _ = source.resolve(parent["id"], parent["conclusions"][0], by_id, parent)
            fn = tree.nodes[root]
            if fn["kind"] != "forall" or fn.get("dependent", True):
                continue
            body = tree.nodes[fn["children"]["body"]]
            if body.get("declaration") != "False" or body["kind"] != "constant":
                continue
            tree, root, _, _ = source.resolve(end["id"], branch["goal"], by_id, end)
            if tree.nodes[root].get("declaration") != "False":
                continue
        except Unsupported:
            continue

        needed = {end["id"]}
        for s in reversed(branch["steps"]):
            if s["id"] in needed:
                needed.update(p["establishedBy"] for p in s["premises"])
        if assumption not in needed:
            continue
        parent["refutation"] = {"assumption": assumption, "end": end["id"]}
        # A consumer of the negation can prove an unrelated proposition.
        # Leave its application and any additional premises in the parent.
        end["contradictionOf"] = assumption
        # Keep the contradiction inside its branch. Only a private final
        # calculation may be joined to the step that rules it out.
        if len(branch["steps"]) < 2 or len(end["premises"]) != 1 or end["kind"] != "application":
            continue
        prev = by_id.get(end["premises"][0]["establishedBy"])
        if (not prev or prev["kind"] != "infer" or prev is not branch["steps"][-2]
                or users[prev["id"]] != {end["id"]} or "calculation" in prev
                or len(prev["graphOccurrences"]) < 2 or not prev["premises"]):
            continue
        item = origins[keys[prev["id"]]][0]
        step = item[3] if item[0] == "uses_data" else item
        last = origins[keys[end["id"]]][0]
        last = last[3] if last[0] == "uses_data" else last
        if any(rule in numbers for rule in (*step[3], last[2])):
            continue
        try:
            tree, root, _, _ = source.resolve(prev["id"], step[1], by_id, prev)
            if not scalar_relation(tree.expression(root, notation)):
                continue
        except Unsupported:
            continue
        prev["leadsToContradiction"] = end["id"]
        if not compact or any(k in prev for k in ("combinedInto", "sharedFact", "internalCalculation")):
            continue
        prev["contradiction"] = {"end": end["id"], "rule": last[2], "rules": list(step[3])}
        end["combinedInto"] = prev["id"]
