"""Check proof-argument sources and lexical scopes in a saved checked-term graph."""

import warnings
from pathlib import Path


# Checked constants and the number of arguments through the last argument of
# the rule. Any further applications consume the result of that inference.
APPLICATION_METHODS = {
    "mt": ("contrapositive", 4),
    "Iff.intro": ("equivalence", 4),
    "False.elim": ("vacuity", 2),
    "False.rec": ("vacuity", 2),
    "Or.elim": ("disjunction_elimination", 6),
    "Nat.strongRecOn": ("strong_induction", 3),
    "Eq.symm": ("symmetry", 4),
    "congrArg": ("congruence", 6),
    "funext": ("extensionality", 5),
    "Set.ext": ("extensionality", 4),
    "le_antisymm": ("antisymmetry", 6),
    "Nat.le_antisymm": ("antisymmetry", 4),
    "Nat.dvd_antisymm": ("antisymmetry", 4),
    "Classical.em": ("excluded_middle", 1),
}

with Path(__file__).with_name("method_rules.tsv").open(encoding="utf-8") as rules:
    for line in rules:
        kind, callee, _module = line.rstrip("\n").split("\t")
        if callee in APPLICATION_METHODS:
            raise ValueError("duplicate method rule: " + callee)
        APPLICATION_METHODS[callee] = (kind, None)


def application_methods(graph):
    for node in graph["nodes"]:
        if node["kind"] != "application":
            continue
        callee = node.get("callee")
        evidence = {"node": node["id"], "name": callee, "formula": node["result"],
                    "arguments": node["arguments"]}
        if node.get("mutualTypes") and len(node["arguments"]) == node["calleeArity"]:
            yield {"kind": "mutual_induction", "evidence": {**evidence, "types": node["mutualTypes"]}}
        if node.get("existenceByContradiction"):
            yield {"kind": "nonconstructive_existence", "evidence": evidence}
        if node.get("swappedBranches"):
            yield {"kind": "symmetry_reduction", "evidence": evidence}
        if node.get("measureInduction"):
            yield {"kind": "monovariant", "evidence": evidence}
        if any(arg.get("instanceOfForall") for arg in node["arguments"]):
            yield {"kind": "specialization", "evidence": {**evidence, "binding": node["binding"]}}
        rule = APPLICATION_METHODS.get(callee)
        if rule is None:
            continue
        kind, arity = rule
        if arity is None:
            arity = node.get("calleeArity")
        # A combined application can have a different final conclusion.
        # Leave such nodes unclassified until intermediate applications are available.
        if len(node["arguments"]) != arity:
            continue
        yield {"kind": kind, "evidence": evidence}


def direct_method(graph):
    """Witness the simple straight-line fragment rooted in local hypotheses."""
    nodes = {node["id"]: node for node in graph["nodes"]}
    path = "root"
    while nodes[path]["kind"] == "lambda":
        path += "/body"
    allowed = {"And.intro", "And.left", "And.right", "Eq.trans", "Nat.le_trans",
               "Or.inl", "Or.inr", "Exists.intro", "Eq.refl", "rfl"}
    body = [n for key, n in nodes.items() if key == path or key.startswith(path + "/")]
    if all(n["kind"] == "application" and ("binding" in n or n.get("callee") in allowed)
           for n in body):
        yield {"kind": "direct_proof", "evidence": {
            "node": path, "formula": nodes[path]["result"],
            "steps": [n["id"] for n in body],
        }}

def graph_gaps(graph):
    if graph.get("version") != 1:
        raise ValueError("unsupported premise graph version")
    nodes = {node["id"]: node for node in graph["nodes"]}
    if len(nodes) != len(graph["nodes"]):
        raise ValueError("duplicate proof occurrence")
    data = graph.get("dataNodes", ())
    data_nodes = {node["id"]: node for node in data}
    if len(data_nodes) != len(data) or nodes.keys() & data_nodes.keys():
        raise ValueError("duplicate data occurrence")
    gaps = []
    visited = set()
    visited_data = set()
    complete = graph.get("completeData") is True
    modes = {"explicit", "implicit", "strictImplicit", "instance"}
    data_children = {"application": {"fn"}, "projection": {"owner"}, "lambda": {"domain", "body"},
                     "forall": {"domain", "body"}, "let": {"domain", "value", "body"}}

    def gap(path, reason):
        gaps.append({"at": path, "reason": reason})

    def data_edge(source, expected, scope, data_binders=()):
        if source != expected:
            gap(expected, "missing or misdirected data source")
        else:
            visit_data(source, scope, data_binders)

    def visit_data(path, scope, data_binders):
        node = data_nodes.get(path)
        if node is None:
            gap(path, "missing data occurrence")
            return
        visited_data.add(path)
        kind = node["kind"]
        if kind == "proof":
            child = path + "/proof"
            if captured := node.get("scope"):
                bindings = captured.get("bindings", ())
                if (not bindings or list(bindings) != [b for b in data_binders if b in bindings]
                        or not captured.get("conclusion")):
                    gap(path, "embedded proof scope disagrees with its data binders")
            if node.get("source") != child:
                gap(child, "missing or misdirected embedded proof")
            elif child in nodes and nodes[child]["result"] != node.get("type"):
                gap(child, "embedded proof conclusion disagrees with the data obligation")
            else:
                if (node.get("expectedType", node.get("type")) != node.get("type")
                        and node.get("defeq") is not True):
                    gap(child, "embedded proof conversion is missing checked evidence")
                visit(child, scope)
        elif kind == "binding":
            if node.get("binding") not in scope:
                gap(path, "data binding outside this scope: " + str(node.get("binding")))
        elif kind == "constant":
            if not node.get("declaration") or not isinstance(node.get("levels"), list):
                gap(path, "missing constant declaration or universe arguments")
        elif kind == "sort":
            if node.get("level") is None:
                gap(path, "missing universe level")
        elif kind == "literal":
            value = node.get("value")
            if (not isinstance(value, str) or node.get("type") not in ("Nat", "String")
                    or node["type"] == "Nat" and not value.isdecimal()):
                gap(path, "invalid literal")
        elif kind in data_children:
            links = node.get("children", {})
            if complete:
                required = data_children[kind]
                if kind == "application":
                    args = node.get("argumentModes", [])
                    if not args or not all(mode in modes for mode in args):
                        gap(path, "missing or invalid application argument modes")
                    required = required | {str(i) for i in range(len(args))}
                elif kind == "projection":
                    if not node.get("structure") or type(node.get("index")) is not int or node["index"] < 0:
                        gap(path, "missing projection identity")
                elif kind in {"lambda", "forall"} and node.get("mode") not in modes:
                    gap(path, "missing binder mode")
                if set(links) != required:
                    gap(path, "incomplete data expression children")
            instances = node.get("instanceChildren", ())
            if len(set(instances)) != len(instances) or any(role not in links for role in instances):
                gap(path, "instance dependencies disagree with data children")
            for role, source in links.items():
                if role not in data_children[kind] and not (kind == "application" and role.isdecimal()):
                    gap(path, "unexpected data child: " + role)
                    continue
                if role == "body":
                    binding = node["binder"]["id"]
                    data_edge(source, f"{path}/{role}", scope | {binding}, (*data_binders, binding))
                else:
                    data_edge(source, f"{path}/{role}", scope, data_binders)
        elif complete or kind != "leaf":
            gap(path, node.get("reason", "unsupported data occurrence"))

    def visit(path, scope):
        node = nodes.get(path)
        if node is None:
            gap(path, "missing proof occurrence")
            return
        visited.add(path)
        kind = node["kind"]
        if kind in {"lambda", "let"}:
            if graph.get("checksDataProofs"):
                data_edge(node.get("dataDomain"), path + "/domain/data", scope)
            if kind == "let" and node["proofValue"]:
                visit(path + "/value", scope)
            elif kind == "let" and graph.get("checksDataProofs"):
                data_edge(node.get("dataValue"), path + "/value/data", scope)
            visit(path + "/body", scope | {node["binder"]["id"]})
        elif kind == "projection":
            if node["proofOwner"]:
                visit(path + "/owner", scope)
            elif graph.get("checksDataProofs"):
                data_edge(node.get("dataOwner"), path + "/owner/data", scope)
        elif kind == "application":
            if "proofIdentity" in node or "freeBindings" in node:
                identity = node.get("proofIdentity")
                original = nodes.get(identity, {})
                free = node.get("freeBindings")
                if (not identity or original.get("proofIdentity") != identity
                        or original.get("callee") != node.get("callee")
                        or not isinstance(free, list) or not set(free) <= scope
                        or free != original.get("freeBindings")):
                    gap(path, "invalid checked proof identity or out-of-scope dependency")
            if "binding" in node:
                if node["binding"] not in scope:
                    gap(path, "callee binding outside this scope: " + node["binding"])
            elif "function" in node:
                if node["function"] != path + "/fn":
                    gap(path, "wrong function source")
                visit(path + "/fn", scope)
            elif node.get("callee") not in graph["declarations"]:
                gap(path, "missing callee declaration")
            arguments = {a["position"]: a for a in node["arguments"]}
            slots = set(node["proofSlots"])
            if "emptyElimination" in node and node["emptyElimination"] not in slots:
                gap(path, "empty elimination is missing its impossible premise")
            if field := node.get("proofField"):
                if not arguments.get(field.get("owner"), {}).get("instance") or not field.get("field"):
                    gap(path, "proof field is missing its checked structure argument")
            if len(arguments) != len(node["arguments"]):
                gap(path, "duplicate argument position")
            if slots != {i for i, a in arguments.items() if "source" in a}:
                gap(path, "proof arguments disagree with instantiated signature")
            if graph.get("checksDataProofs"):
                for pos in sorted(arguments.keys() - slots):
                    data_edge(arguments[pos].get("dataSource"), f"{path}/{pos}/data", scope)
            for pos in sorted(slots):
                arg = arguments.get(pos, {})
                child = f"{path}/{pos}"
                if arg.get("source") != child:
                    gap(child, "missing or misdirected premise: " + arg.get("type", "unknown"))
                if child in nodes and nodes[child]["result"] != arg.get("sourceType"):
                    gap(child, "source conclusion disagrees with checked argument")
                if (graph.get("checksDefeq") and arg.get("type") != arg.get("sourceType")
                        and arg.get("defeq") is not True):
                    gap(child, "premise conversion is missing checked evidence")
                visit(child, scope)
        else:
            gap(path, node.get("reason", "unsupported proof occurrence"))

    visit("root", set())
    if boundary := graph.get("statementBoundary"):
        path = boundary.get("source", "")
        leading = "root"
        while nodes.get(leading, {}).get("kind") == "lambda" and leading != path:
            leading += "/body"
        if (not graph.get("checksDefeq") or boundary.get("defeq") is not True
                or leading != path or nodes.get(path, {}).get("kind") != "lambda"
                or boundary.get("sourceType") != nodes[path]["result"] or not boundary.get("type")):
            gap(path, "invalid checked statement binder boundary")
    if graph.get("checksDataProofs"):
        data_edge(graph.get("dataStatement"), "statement/data", set())
    for path in sorted(nodes.keys() - visited):
        gap(path, "unreachable proof occurrence")
    for path in sorted(data_nodes.keys() - visited_data):
        gap(path, "unreachable data occurrence")
    return gaps


def construction_fields(ir):
    """Index local construction proofs separately from source theorems."""
    for name, entry in ir.get("notationInfo", {}).items():
        equation = entry.get("equation") or {}
        record = equation.get("structure") or {}
        if record.get("local") and record.get("object") == name:
            for field in record["proofObligations"]:
                yield (name, field["projection"], field["position"]), (record, field)


def construction_row(key, data, label):
    name, projection, position = key
    record, field = data
    if field.get("defeq") is not True or not field.get("proof"):
        reason = field.get("gap", "missing checked field proof")
        raise ValueError(f"Construction {name}, {projection}: {reason}")
    return {**field["proof"], "display": name, "name": f"{name}#{position}",
            "axioms": record["axioms"], "construction": {
                "label": label, "object": name, "application": record["application"],
                "projection": projection, "position": position, "proposition": field["proposition"],
                "required": field.get("required")}}


def graph_report(ir, theorem):
    rows = [r for r in ir["declarations"] if not theorem or theorem in (r["name"], r["display"])]
    if theorem and not rows:
        rows = [construction_row(key, data, "") for key, data in construction_fields(ir) if key[0] == theorem]
    elif theorem and len(rows) != 1:
        raise ValueError("ambiguous theorem")
    if not rows:
        raise ValueError("missing or ambiguous theorem")
    report = {}
    for row in rows:
        if "sorryAx" in row["axioms"]:
            raise ValueError("proof depends on sorryAx: " + row["display"])
        graph = row.get("premiseGraph")
        if graph is None:
            raise ValueError("missing premise graph for " + row["display"] + "; re-extract its .lean source")
        report[row["name"]] = {**graph, "gaps": graph_gaps(graph)}
    return report


def check_premises(ir, row):
    if "sorryAx" in row["axioms"]:
        raise ValueError("proof depends on sorryAx: " + row["display"])
    if row.get("premiseGraph") is None:
        message = "missing premise graph for " + row["display"] + "; re-extract its .lean source"
        if ir["format"] == "lean-proof-ir-2":
            warnings.warn("Legacy IR, premises unchecked: " + message, stacklevel=2)
            return
        raise ValueError(message)
    gaps = graph_gaps(row["premiseGraph"])
    if gaps:
        first = gaps[0]
        raise ValueError(f"{row['display']} at {first['at']}: {first['reason']} ({len(gaps)} graph issues)")
