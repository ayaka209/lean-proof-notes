"""Project checked proof terms into scoped deductions and rewrite certificates."""

from local_proof import ProofBlock, split_proposition


class Unsupported(Exception):
    pass


_REFLEXIVITY = {"rfl", "Eq.refl", "HEq.refl"}
_REWRITES = {"Eq.mp", "Eq.mpr", "of_eq_true"}
_CERTIFICATE_NODES = _REFLEXIVITY | {
    "id", "Eq.mp", "Eq.mpr", "Eq.symm", "Eq.trans",
    "congr", "congrArg", "congrFun", "congrFun'", "propext", "of_eq_true",
    "eq_true", "eq_self", "True.intro",
}
_NATURAL_ELIMINATORS = {
    "Nat.rec": ("induction", 3, 1, 2),
    "Nat.recAux": ("induction", 3, 1, 2),
    "Nat.recOn": ("induction", 1, 2, 3),
    "Nat.casesOn": ("cases", 1, 2, 3),
}


def sources(node):
    return [arg["source"] for arg in node.get("arguments", ())
            if "source" in arg and not arg.get("instance")]


def structured_rules(graph):
    return {node["callee"] for node in graph.get("nodes", ())
            if "callee" in node and (
                node.get("elimination") or node.get("transport") or node.get("transportConclusion")
                 or node.get("constructorContradiction") or "emptyElimination" in node
                or node.get("prefixConclusion") and node.get("callee") in _REWRITES)}


def antecedent(formula):
    """Read the outer implication emitted by Lean's formula extractor."""
    if parts := split_proposition(formula, " => "):
        return parts[0]
    raise Unsupported


def body_deductions(graph, fold_simp, normalized=(), *, natural_induction=False,
                    target=None, binders=(), component=None, origins=None):
    nodes = {n["id"]: n for n in graph.get("nodes", ())}
    data = {n["id"]: n for n in graph.get("dataNodes", ())}
    used_bindings = {n["binding"] for collection in (nodes, data) for n in collection.values() if "binding" in n}
    declarations = graph.get("declarations", {})
    arguments_by_source = {a["source"]: a for n in nodes.values() for a in n.get("arguments", ())
                           if "source" in a and not a.get("instance")}
    scoped_rewrites = set()
    for identifier, node in nodes.items():
        if node.get("elimination") or "emptyElimination" in node:
            while identifier not in scoped_rewrites:
                scoped_rewrites.add(identifier)
                if "/" not in identifier:
                    break
                identifier = identifier.rsplit("/", 1)[0]
    path, bindings = "root", {}
    outer = []
    assumption_refs = {}
    class_refs = {}
    assumption_count = 0
    boundary = graph.get("statementBoundary")
    if boundary and (boundary.get("defeq") is not True or natural_induction):
        return None
    while (node := nodes.get(path, {})).get("kind") == "lambda":
        if boundary and path == boundary["source"]:
            if target is not None and " ".join(target.split()) != " ".join(boundary["type"].split()):
                return None
            break
        b = node["binder"]
        index = len(outer)
        outer.append(b)
        declared = binders[index] if index < len(binders) else {}
        bindings[b["id"]] = declared["type"] if b["kind"] == declared.get("kind") == "hyp" else b["type"]
        if declared.get("kind") in {"class", "hyp"}:
            assumption_count += 1
            if b["kind"] == declared["kind"] == "hyp":
                assumption_refs[b["id"]] = f"root/a{assumption_count}"
            if b["kind"] == declared["kind"] == "class" and b["type"] == declared["type"]:
                class_refs[b["id"]] = (declared["type"], f"root/a{assumption_count}", b["id"])
        path += "/body"
    if path not in nodes:
        return None

    def emit(steps, at, step, *related):
        steps.append(step)
        if origins is not None:
            # Keep the tuple alive so discarded candidate steps cannot reuse its identity.
            origins[id(step)] = (step, tuple(dict.fromkeys((at, *related))))

    def structure_sources(node, scope):
        """Follow the actual owner of a checked law to stated structure assumptions."""
        field = node.get("proofField")
        if not field:
            return None
        position = field.get("owner", -1)
        if not 0 <= position < len(node["arguments"]):
            return None
        owner = node["arguments"][position]
        if not owner.get("instance"):
            return None
        premises, occurrences = {}, {}

        def follow(at):
            proof = at in nodes
            source = nodes[at] if proof else data.get(at)
            if source is None:
                return False
            occurrences[at] = None
            if (binding := source.get("binding")) and not source.get("arguments"):
                if binding not in scope or binding not in class_refs:
                    return False
                premises[class_refs[binding]] = None
                return True
            if proof and source.get("classResult") and source.get("callee"):
                arguments = source.get("arguments", ())
                inputs = [arg for arg in arguments if "source" in arg]
                if any(not arg.get("instance") for arg in inputs):
                    return False
                # Class-valued proof arguments carry the inherited laws. The
                # data parameters to these conversions supply their operations.
                paths = [arg["source"] for arg in inputs] or [
                    arg["dataSource"] for arg in arguments if arg.get("instance") and "dataSource" in arg]
            elif source["kind"] == "proof" and not proof:
                paths = [source["source"]]
            else:
                children = source.get("children", {})
                paths = [children[role] for role in source.get("instanceChildren", ())]
            return bool(paths) and all(follow(path) for path in paths)

        start = owner.get("source", owner.get("dataSource"))
        if start is not None and follow(start):
            return tuple(premises), tuple(occurrences)
        return None

    def require_data(roots, scope, steps):
        premises, occurrences = {}, []

        def establish(at, node, source, available, deductions):
            proof = nodes[source]
            actual = visit(source, available, deductions)
            expected = node.get("expectedType", proof["result"])
            if expected == proof["result"]:
                expected = actual
            if actual != expected:
                if node.get("defeq") is not True:
                    raise Unsupported
                emit(deductions, source, ("conversion", expected, actual), at)
            binding = proof.get("binding") if not proof.get("arguments") else None
            reference = assumption_refs.get(binding) if actual == expected else None
            return expected, reference, binding

        def follow(at, local):
            node = data[at]
            if node["kind"] == "proof":
                source = node["source"]
                proof = nodes[source]
                enclosing = {binder["id"]: binder for binder in local}
                if (proof.get("binding") in enclosing and not proof.get("arguments")
                        and node.get("expectedType", proof["result"]) == proof["result"]):
                    # This is an assumption of the data function itself.
                    return
                if captured := node.get("scope"):
                    ids = captured["bindings"]
                    if ids != [identifier for identifier in enclosing if identifier in ids]:
                        raise Unsupported
                    binders = [enclosing[identifier] for identifier in ids]
                    available = {**scope, **{b["id"]: b["type"] for b in binders}}
                    deductions = []
                    final, _, _ = establish(at, node, source, available, deductions)
                    conclusion = captured["conclusion"]
                    emit(steps, at, ("data_subproof", conclusion, binders, final, deductions), source)
                    premise = (conclusion, None, None)
                elif local and any(n.get("binding") in enclosing for collection in (nodes, data)
                                   for key, n in collection.items() if key == source or key.startswith(source + "/")):
                    # Older graphs have no checked abstraction for this scope.
                    raise Unsupported
                else:
                    premise = establish(at, node, source, scope, steps)
                premises[premise] = None
                occurrences.extend((at, source))
                return
            # Keep the full let expression in the checked graph. A dead local
            # definition contributes no premises to the displayed deduction.
            if node["kind"] == "let" and node["binder"]["id"] not in used_bindings:
                # Old sparse graphs could omit a closed body entirely.
                if body := node["children"].get("body"):
                    follow(body, local)
                return
            for role, child in node.get("children", {}).items():
                follow(child, (*local, node["binder"]) if role == "body" else local)

        for root in roots:
            follow(root, ())
        return tuple(premises), tuple(occurrences)

    def data_arguments(node):
        if "emptyElimination" in node:
            # The impossible premise closes the application. Its motive and
            # the arguments to the unreachable result need no deductions.
            return ()
        return (arg["dataSource"] for arg in node.get("arguments", ())
                if "dataSource" in arg and not arg.get("instance"))

    def attach_data(steps, premises, paths):
        if premises:
            step = steps[-1]
            # A projection can return an existing step (for example a witness).
            # Different layers may then attach data obligations to the same
            # deduction. Keep binding identity and all distinct graph paths.
            core = step
            if step[0] == "uses_data":
                core = step[3]
                premises = tuple(dict.fromkeys((*step[2], *premises)))
            wrapped = ("uses_data", step[1], premises, core)
            steps[-1] = wrapped
            if origins is not None:
                related = tuple(dict.fromkeys((*origins[id(step)][1], *paths)))
                origins[id(wrapped)] = (wrapped, related)

    def certificate(paths, scope, deductions):
        premises, rules = {}, {}
        certificate_paths = []

        def trace(at, local):
            node = nodes.get(at, {})
            kind = node.get("kind")
            if kind in {"lambda", "let"}:
                if kind == "let" and node["proofValue"]:
                    trace(at + "/value", local)
                trace(at + "/body", local | {node["binder"]["id"]})
            elif kind == "projection" and node["proofOwner"]:
                trace(at + "/owner", local)
            elif kind == "application":
                if not local and structure_sources(node, scope):
                    premises[consume(at, scope, deductions)] = None
                    certificate_paths.append(at)
                    return
                inputs, related = require_data(data_arguments(node), scope, deductions)
                premises.update(dict.fromkeys(formula for formula, _, _ in inputs))
                certificate_paths.extend(related)
                if name := node.get("callee"):
                    if name not in _CERTIFICATE_NODES and not (
                        node.get("conjunctionElimination") or node.get("transport") or node.get("transportConclusion")
                        or node.get("constructorContradiction")
                    ):
                        # A rule name can label several distinct applications
                        # underneath a congruence or a transitivity proof.
                        rules[name] = None
                        certificate_paths.append(at)
                elif name := node.get("binding"):
                    if name not in local:
                        if name not in scope:
                            raise Unsupported
                        premises[scope[name]] = None
                elif source := node.get("function"):
                    trace(source, local)
                else:
                    raise Unsupported
                for source in sources(node):
                    trace(source, local)
            else:
                raise Unsupported

        for at in paths:
            if at in scoped_rewrites:
                # A certificate with cases can establish its equation in a
                # scoped proof before the equation is used for rewriting.
                local_deductions = []
                try:
                    equation = consume(at, scope, local_deductions)
                except Unsupported:
                    pass
                else:
                    deductions.extend(local_deductions)
                    premises[equation] = None
                    continue
            trace(at, set())
        return tuple(premises), tuple(rules), tuple(certificate_paths)

    def consume(at, scope, steps):
        actual = visit(at, scope, steps)
        argument = arguments_by_source.get(at)
        if argument is None or argument["type"] in {actual, nodes[at]["result"]}:
            return actual
        if graph.get("checksDefeq") and argument.get("defeq") is not True:
            raise Unsupported
        expected = argument["type"]
        emit(steps, at, ("conversion", expected, actual))
        return expected

    def introduce_let(at, scope, steps):
        node = nodes[at]
        binder = node["binder"]
        if node["proofValue"] and (binder["id"] in used_bindings or not graph.get("checksDataProofs")):
            value = visit(at + "/value", scope, steps)
            if value != binder["type"]:
                emit(steps, at, ("conversion", binder["type"], value), at + "/value")
        elif binder["id"] in used_bindings or not graph.get("checksDataProofs"):
            roots = (node["dataValue"],) if "dataValue" in node else ()
            required, related = require_data(roots, scope, steps)
            emit(steps, at, ("define", binder["name"], binder["value"]))
            attach_data(steps, required, related)
        return {**scope, binder["id"]: binder["type"]}

    def block(at, scope, steps):
        conclusion = consume(at, scope, steps)
        return ProofBlock(conclusion, tuple(steps))

    def apply_remaining(at, result, prefix, arguments, scope, steps):
        if arguments:
            premises = tuple(consume(a["source"], scope, steps) for a in arguments
                             if "source" in a and not a.get("instance"))
            method = "By specialization" if any("value" in a for a in arguments) else "By applying the implication"
            emit(steps, at, ("infer", result, (prefix, *premises), (), method))

    def visit(at, scope, steps):
        if (node := nodes.get(at)) is None:
            raise Unsupported
        roots = (node["dataOwner"],) if "dataOwner" in node else data_arguments(node)
        required, related = require_data(roots, scope, steps)
        first = len(steps)
        result = project(at, scope, steps)
        if required:
            if len(steps) == first or steps[-1][1] != result:
                raise Unsupported
            attach_data(steps, required, related)
        return result

    def project(at, scope, steps):
        node = nodes.get(at, {})
        kind = node.get("kind")
        result = node.get("result")
        if result in normalized:
            emit(steps, at, ("infer", result, (), (), "By algebraic simplification"))
            return result
        if kind == "lambda":
            first = at
            binders = []
            local = dict(scope)
            while node.get("kind") == "lambda":
                binder = node["binder"]
                binders.append(binder)
                local[binder["id"]] = binder["type"]
                at += "/body"
                node = nodes.get(at, {})
            deductions = []
            final = visit(at, local, deductions)
            emit(steps, first, ("subproof", result, binders, final, deductions))
            return result
        if kind == "let":
            inner = visit(at + "/body", introduce_let(at, scope, steps), steps)
            if result != inner:
                emit(steps, at, ("infer", result, (inner,), (), "By substituting the local definition"))
            return result
        if kind == "projection" and node["proofOwner"]:
            owner = visit(at + "/owner", scope, steps)
            emit(steps, at, ("infer", result, (owner,), (), "By taking a component"))
            return result
        if kind == "projection" and (owner := node.get("dataOwner")) in data:
            if data[owner]["kind"] == "binding" and data[owner]["binding"] not in scope:
                raise Unsupported
            if at == path:
                result = graph.get("conclusion", result)
            emit(steps, at, ("property", result, node["owner"]), owner)
            return result
        if kind != "application":
            raise Unsupported
        arguments = sources(node)
        if binding := node.get("binding"):
            if binding not in scope:
                raise Unsupported
            if not node["arguments"]:
                return scope[binding]
            premises = tuple(consume(source, scope, steps) for source in arguments)
            emit(steps, at, ("infer", result, (scope[binding], *premises), (), "By applying the hypothesis"))
            return result
        if function := node.get("function"):
            premises = tuple(consume(source, scope, steps) for source in (function, *arguments))
            emit(steps, at, ("infer", result, premises, (), "By applying the preceding implication"))
            return result
        name = node.get("callee")
        if not name or name not in declarations:
            raise Unsupported
        args = node["arguments"]
        if "emptyElimination" in node:
            major = args[node["emptyElimination"]].get("source")
            if not major:
                raise Unsupported
            premise = consume(major, scope, steps)
            # The empty subject closes the entire application, including any
            # arguments to the result of the dependent eliminator.
            emit(steps, at, ("contradiction", result, premise), major)
        elif elimination := node.get("conjunctionElimination"):
            paths = {arg["position"]: arg["source"] for arg in args if "source" in arg}
            major = paths.get(elimination["major"])
            minor = paths.get(elimination["minor"])
            if not major or not minor:
                raise Unsupported
            premise = consume(major, scope, steps)
            local = dict(scope)
            parts = []
            for _ in range(2):
                branch = nodes.get(minor, {})
                binder = branch.get("binder", {})
                if branch.get("kind") != "lambda" or binder.get("kind") != "hyp":
                    raise Unsupported
                parts.append(binder["type"])
                local[binder["id"]] = binder["type"]
                minor += "/body"
            emit(steps, at, ("conjuncts", premise, parts))
            inner = visit(minor, local, steps)
            if inner != result:
                emit(steps, at, ("infer", result, (inner,), (), "By unfolding the definition"))
        elif name == "Iff.intro" and len(arguments) == 2:
            directions = tuple(block(argument, scope, []) for argument in arguments)
            required = tuple(arguments_by_source[argument]["type"] for argument in arguments)
            emit(steps, at, ("equivalence", result, required, directions))
        elif name == "Exists.intro" and len(node["arguments"]) == 4 and len(arguments) == 1:
            witness = node["arguments"][2]
            property = consume(arguments[0], scope, steps)
            emit(steps, at, ("witness", result, witness["value"], witness["type"], property))
        elif name == "id" and len(arguments) == 1:
            inner = visit(arguments[0], scope, steps)
            if result != inner:
                emit(steps, at, ("infer", result, (inner,), (), "By unfolding the definition"))
        elif name == "dite" and len(arguments) == 2:
            cases = []
            for argument in arguments:
                branch = nodes.get(argument, {})
                if branch.get("kind") != "lambda" or branch["binder"]["kind"] != "hyp":
                    raise Unsupported
                binder = branch["binder"]
                deductions = []
                inner = visit(argument + "/body", {**scope, binder["id"]: binder["type"]}, deductions)
                if inner != result:
                    emit(deductions, at, ("conversion", result, inner), argument + "/body")
                cases.append((binder["type"], deductions))
            emit(steps, at, ("cases", result, None, cases))
        elif (name in {"Or.casesOn", "Or.elim"} and len(arguments) >= 3
              or name == "Or.rec" and len(args) == 6 and len(arguments) == 3):
            if name == "Or.rec":
                # The primitive recursor puts the disjunction after its branches.
                left, right, major, *extra = arguments
            else:
                major, left, right, *extra = arguments
            split = visit(major, scope, steps)
            additional = {}
            cases = []
            for argument in (left, right):
                branch = nodes.get(argument, {})
                if branch.get("kind") != "lambda" and not extra:
                    guard = antecedent(branch["result"])
                    deductions = []
                    rule = visit(argument, scope, deductions)
                    emit(deductions, at, ("infer", result, (rule, guard), (), "By applying the implication"),
                         argument)
                    cases.append((guard, deductions))
                    continue
                if branch.get("kind") != "lambda" or branch["binder"]["kind"] != "hyp":
                    raise Unsupported
                binder = branch["binder"]
                branch_scope = {**scope, binder["id"]: binder["type"]}
                body = argument + "/body"
                for source in extra:
                    inner = nodes.get(body, {})
                    if inner.get("kind") != "lambda" or inner["binder"]["kind"] != "hyp":
                        raise Unsupported
                    identifier = inner["binder"]["id"]
                    body += "/body"
                    if identifier in used_bindings:
                        if source not in additional:
                            additional[source] = consume(source, scope, steps)
                        branch_scope[identifier] = additional[source]
                deductions = []
                inner = visit(body, branch_scope, deductions)
                if inner != result:
                    emit(deductions, at, ("conversion", result, inner), body)
                cases.append((binder["type"], deductions))
            emit(steps, at, ("cases", result, split, cases))
        elif name in {"Exists.casesOn", "Exists.elim"} and len(arguments) == 2:
            major, minor = arguments
            premise = visit(major, scope, steps)
            witness = nodes.get(minor, {}).get("binder")
            property = nodes.get(minor + "/body", {}).get("binder")
            if not witness or witness["kind"] != "var" or not property or property["kind"] != "hyp":
                raise Unsupported
            deductions = []
            inner = visit(minor + "/body/body", {**scope, property["id"]: property["type"]}, deductions)
            # The checked eliminator requires this branch to return its conclusion.
            if inner != result:
                emit(deductions, at, ("conversion", result, inner), minor + "/body/body")
            emit(steps, at, ("exists", result, premise, witness, property["type"], deductions))
        elif node.get("constructorContradiction"):
            premises = tuple(consume(argument, scope, steps) for argument in arguments)
            emit(steps, at, ("infer", result, premises, (), "Since the constructors are distinct"))
        elif name in _REWRITES:
            prefix = node.get("prefixConclusion", result)
            certificates = []
            data_roots = []
            tail = at
            while nodes[tail].get("callee") in _REWRITES:
                step = nodes[tail]
                arity = step["calleeArity"]
                if tail != at and len(step["arguments"]) > arity:
                    break
                if tail != at:
                    data_roots.extend(data_arguments(step))
                core = [a["source"] for a in step["arguments"][:arity] if "source" in a and not a.get("instance")]
                if step["callee"] == "of_eq_true" and len(core) == 1:
                    certificates.extend(core)
                    tail = None
                    break
                if len(core) != 2:
                    raise Unsupported
                equation, tail = core
                certificates.append(equation)
                if not fold_simp:
                    break
            equations = tuple(nodes[e]["result"] for e in certificates)
            premises, rules, certificate_paths = certificate(certificates, scope, steps)
            if tail is not None and fold_simp and nodes[tail].get("callee") in _REFLEXIVITY:
                data_roots.extend(data_arguments(nodes[tail]))
            required, related_data = require_data(data_roots, scope, steps)
            required_formulas = tuple(formula for formula, _, _ in required)
            # Link the inner calls to the step that actually cites them.
            folded_paths = certificate_paths if fold_simp else ()
            if tail is None or fold_simp and nodes[tail].get("callee") in _REFLEXIVITY:
                if not fold_simp:
                    emit(steps, certificates[0], ("infer", equations[0], premises, rules, "By rewriting"), *certificate_paths)
                related = certificates + ([tail] if tail is not None else [])
                emit(steps, at, ("infer", prefix, (*(premises if fold_simp else equations), *required_formulas),
                                 rules if fold_simp else (), "By simplification"), *related, *folded_paths, *related_data)
            else:
                rewritten = consume(tail, scope, steps)
                if not fold_simp:
                    emit(steps, certificates[0], ("infer", equations[0], premises, rules, "By rewriting"), *certificate_paths)
                emit(steps, at, ("infer", prefix, (rewritten, *(premises if fold_simp else equations), *required_formulas),
                                 rules if fold_simp else (), "By substitution"), *certificates, *folded_paths, *related_data)
            apply_remaining(at, result, prefix, args[node["calleeArity"]:], scope, steps)
        elif name in _REFLEXIVITY:
            emit(steps, at, ("infer", result, (), (), "By reflexivity"))
        elif node.get("transport") or node.get("transportConclusion"):
            transport = node.get("transport")
            if transport:
                arity = transport["arity"]
                transported = transport["conclusion"] if len(args) > arity else result
                if any("source" not in args[transport[role]] for role in ("equality", "minor")):
                    raise Unsupported
            else:
                transported, arity = node["transportConclusion"], node["calleeArity"]
            inputs = [arg["source"] for arg in args[:arity] if "source" in arg and not arg.get("instance")]
            if len(inputs) < 2:
                raise Unsupported
            premises = tuple(consume(argument, scope, steps) for argument in inputs)
            emit(steps, at, ("infer", transported, premises, (), "By substitution"))
            apply_remaining(at, result, transported, args[arity:], scope, steps)
        elif name == "Trans.trans" and len(arguments) == 2:
            premises = tuple(consume(argument, scope, steps) for argument in arguments)
            emit(steps, at, ("infer", result, premises, (), "By transitivity"))
        elif name in _NATURAL_ELIMINATORS or (name == "Nat.le.rec" and len(args) == 6):
            if name == "Nat.le.rec":
                if "source" not in args[5]:
                    raise Unsupported
                # Induction on m ≤ n starts at m and requires that bound on n.
                rule, index, base, successor, required = "induction", 4, 2, 3, 5
                start = args[0]["value"]
            else:
                rule, index, base, successor = _NATURAL_ELIMINATORS[name]
                required, start = 4, None
            if len(args) < required or any("source" not in args[pos] for pos in (base, successor)):
                raise Unsupported
            cases = tuple(block(args[pos]["source"], scope, []) for pos in (base, successor))
            premises = tuple(consume(a["source"], scope, steps) for a in args[required:]
                             if "source" in a and not a.get("instance"))
            emit(steps, at, ("natural", result, rule, args[index]["value"], cases, premises, start))
        elif name == "Nat.brecOn":
            # Replaying the generated worker as a citation would hide the
            # recursive proof. Keep this projection open until its cases are recovered.
            raise Unsupported
        elif elimination := node.get("elimination"):
            minors = elimination["minors"]
            if any("source" not in args[pos] for pos in minors):
                raise Unsupported
            index = elimination.get("subjectIndex", elimination["major"])
            subject = args[index].get("value") if index < len(args) else None
            blocks = tuple(block(args[pos]["source"], scope, []) for pos in minors)
            required = tuple(args[pos]["type"] for pos in minors)
            arity = node["calleeArity"]
            prefix = node.get("prefixConclusion", result)
            premises = tuple(consume(arg["source"], scope, steps) for pos, arg in enumerate(args[:arity])
                             if pos not in minors and "source" in arg and not arg.get("instance"))
            emit(steps, at, ("elimination", prefix, elimination["rule"], subject, blocks, premises, required))
            apply_remaining(at, result, prefix, args[arity:], scope, steps)
        elif name in {"Nat.strongRecOn", "WellFounded.induction"} or node.get("mutualTypes"):
            premises = tuple(consume(argument, scope, steps) for argument in arguments)
            emit(steps, at, ("infer", result, premises, (name,), "By induction"))
        elif structure := structure_sources(node, scope):
            premises, occurrences = structure
            inputs = tuple(consume(argument, scope, steps) for argument in arguments)
            emit(steps, at, ("stated_law", result, premises, inputs), *occurrences)
        else:
            instantiation = []
            for argument in node["arguments"]:
                if argument.get("instance"):
                    instantiation.append(("instance", argument["type"]))
                elif "source" in argument:
                    instantiation.append(("premise", consume(argument["source"], scope, steps)))
                else:
                    instantiation.append(("value", argument["value"]))
            emit(steps, at, ("application", result, name, tuple(instantiation)))
        return result

    steps = []
    try:
        if component is not None:
            while nodes[path]["kind"] == "let":
                bindings = introduce_let(path, bindings, steps)
                path += "/body"
            if component not in sources(nodes[path]):
                return None
            return block(component, bindings, steps)
        if natural_induction:
            root = nodes[path]
            if (len(outer) != 1 or outer[0]["type"] not in {"ℕ", "Nat"}
                    or root.get("callee") not in {"Nat.rec", "Nat.recAux"}):
                return None
            arguments = sources(root)
            if (len(arguments) != 2 or len(root["arguments"]) != 4
                    or root["arguments"][-1].get("value") != outer[0]["name"]):
                return None
            base, successor = arguments
            variable = nodes[successor].get("binder", {})
            hypothesis = nodes.get(successor + "/body", {}).get("binder", {})
            if variable.get("type") not in {"ℕ", "Nat"} or hypothesis.get("kind") != "hyp":
                return None
            base_steps, successor_steps = [], []
            base_target = consume(base, {}, base_steps)
            local = {hypothesis["id"]: hypothesis["type"]}
            successor_target = visit(successor + "/body/body", local, successor_steps)
            return (outer[0]["name"], root["result"],
                    (base_target, base_steps),
                    (variable["name"], hypothesis["type"], successor_target, successor_steps))
        actual = visit(path, bindings, steps)
        if boundary and path != boundary["source"]:
            return None
        if declared := (boundary["type"] if boundary else graph.get("conclusion")):
            if actual != declared:
                emit(steps, path, ("conversion", declared, actual))
                actual = declared
        if target is not None and actual != target:
            remaining = binders[len(outer):]
            if graph.get("conclusion") and remaining:
                # Lean checked the declared type at the end of the proof's
                # leading lambdas. Instantiate the rest with the theorem's inputs.
                premises = tuple(b["type"] for b in remaining if b["kind"] == "hyp")
                method = ("By specialization" if any(b["kind"] == "var" for b in remaining)
                          else "By applying the preceding implication")
                emit(steps, path, ("infer", target, (actual, *premises), (), method))
                return steps
            # The checked term may end in a function rather than a lambda.
            # Use the remaining theorem hypotheses to discharge implications.
            candidate = actual
            premises = []
            while candidate != target:
                try:
                    premise = antecedent(candidate)
                except Unsupported:
                    break
                premises.append(premise)
                candidate = candidate[len(premise) + len("( => "):-1]
            if candidate == target and premises:
                emit(steps, path, ("infer", target, (actual, *premises), (), "By applying the preceding implication"))
    except Unsupported:
        return None
    return steps
