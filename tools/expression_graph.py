"""Lower checked statement occurrences without parsing their printed formulas."""

from proof_expr import Expr, SETS, Unsupported, _checked_expression


_LOGIC = {"Or": "∨", "And": "∧", "Iff": "<=>", "Not": "¬"}


def statement_roots(graph, binders, declarations, *, reference=False):
    """The two telescopes have separate local IDs. Align by checked position."""
    if reference:
        nodes = {n["id"]: n for n in graph.get("expressionNodes", ())}
        path = "display/reference"
    elif graph.get("completeData"):
        nodes = {n["id"]: n for n in graph["dataNodes"] if n["id"].startswith("statement/")}
        path = graph["dataStatement"]
    else:
        return {}, None
    if path not in nodes:
        return {}, None
    roots, names = {}, {}
    for binder in binders:
        node = nodes[path]
        if node["kind"] != "forall" or node["binder"]["kind"] != binder["kind"]:
            return {}, None
        if binder["kind"] in {"hyp", "class"}:
            roots[binder["id"]] = node["children"]["domain"]
        names[node["binder"]["id"]] = binder["name"]
        path = node["children"]["body"]
    roots[None] = path
    return roots, StatementTree(nodes, names, declarations)


class StatementTree:
    def __init__(self, nodes, names, declarations):
        self.declarations = declarations
        self.nodes = nodes
        self.names = names

    def expression(self, path, notation):
        return self._read(path, self.names, notation, True)

    def _paths(self, root, operator):
        """A nested frame must justify every intermediate head and cover all
        explicit slots, including siblings split across different operands."""
        targets, slots = [], {}
        for route, via in operator.routes:
            node = root
            for depth, position in enumerate(route):
                if node["kind"] != "application":
                    return None
                if depth and self.nodes[node["children"]["fn"]].get("declaration") != via[depth - 1]:
                    return None
                slot = str(position)
                if position >= len(node["argumentModes"]) or slot not in node["children"]:
                    return None
                slots.setdefault(node["id"], set()).add(position)
                node = self.nodes[node["children"][slot]]
            targets.append(node["id"])
        for path, used in slots.items():
            modes = (root if path == root["id"] else self.nodes[path])["argumentModes"]
            if used != {i for i, mode in enumerate(modes) if mode == "explicit"}:
                return None
        return targets

    def _single_law(self, signature, args, notation):
        """Instantiate the checked field without substituting printed names."""
        evidence = signature.get("singleLaw")
        if (not evidence or signature["body"] != "Prop"
                or not evidence.get("constructor") or not evidence.get("projection")):
            return None
        params = [b["id"] for b in signature["binders"] if b.get("explicit")]
        nodes = {n["id"]: n for n in evidence.get("nodes", ())}
        # Refuse nested scopes or erased operands. A display view does not
        # carry enough information to rename binders under substitution.
        if ("display/law" not in nodes or len(params) != len(args)
                or any(n["kind"] not in {"application", "constant", "binding", "literal"} for n in nodes.values())
                or {n["binding"] for n in nodes.values() if n["kind"] == "binding"} != set(params)):
            return None
        tree = StatementTree(nodes, dict(zip(params, args)), self.declarations)
        try:
            return tree.expression("display/law", notation)
        except Unsupported:
            return None

    def _read(self, path, names, notation, proposition=False):
        node = self.nodes[path]
        kind = node["kind"]
        children = node.get("children", {})

        def read(child, prop=False):
            return self._read(child, names, notation, prop)

        def fresh(base):
            var = base
            # Avoid shadowing both other local binders and later theorem inputs.
            index = 0
            while var in names.values():
                index += 1
                var = f"{base}_{index}"
            return var

        def scope(binding, prop=False):
            binder = binding["binder"]
            var = fresh("h" if binder["kind"] == "hyp" else binder["name"])
            inner = {**names, binder["id"]: var}
            return Expr(var), self._read(binding["children"]["body"], inner, notation, prop)

        def quantified(symbol, binding):
            var, body = scope(binding, True)
            domain = read(binding["children"]["domain"])
            return Expr("checked-binder", (Expr(symbol), Expr("binder", (var,)),
                        Expr("domain", (domain,)), Expr("body", (body,))),
                        (symbol + " (", ":", "),", ""))

        if kind == "binding" and node["binding"] in names:
            value = names[node["binding"]]
            return value if isinstance(value, Expr) else Expr(value)
        if kind == "sort" and isinstance(node.get("level"), dict) and "succ" in node["level"]:
            return Expr("Type")
        if kind == "constant":
            name = node["declaration"]
            entry = self.declarations.get(name)
            if name in SETS or (entry and not entry["signature"]["binders"]
                                and not entry["class"] and name not in names.values()):
                return Expr(name)
        if kind == "literal" and node["type"] == "Nat":
            return Expr(node["value"])
        if kind == "lambda" and node["binder"]["kind"] == "var":
            return Expr("lambda", scope(node))
        # A dependent function type and a universal proposition share the
        # same Lean constructor. Only introduce a quantifier in a known Prop.
        if kind == "forall" and not node.get("isProp", proposition):
            if "isProp" not in node:
                raise Unsupported("unknown result sort of a dependent function")
            if not node["dependent"]:
                return Expr("→", (read(children["domain"]), read(children["body"])))
            var, body = scope(node)
            return Expr("Π", (Expr("∈", (var, read(children["domain"]))), body))
        if kind == "forall" and node["binder"]["kind"] == "hyp":
            domain = read(children["domain"], True)
            # A dependent proof argument cannot be dropped as an implication.
            if node.get("dependent") or any(n.get("binding") == node["binder"]["id"] for n in self.nodes.values()):
                raise Unsupported("dependent proof binder")
            return Expr("=>", (domain, read(children["body"], True)))
        if kind == "forall" and node["binder"]["kind"] == "var":
            return quantified("∀", node)
        if kind != "application":
            raise Unsupported("no direct layout for " + kind)
        fn = self.nodes[children["fn"]]
        explicit = [i for i, mode in enumerate(node["argumentModes"]) if mode == "explicit"]
        if fn["kind"] in {"binding", "lambda", "application"} and explicit and len(explicit) == len(node["argumentModes"]):
            return Expr("@", (read(children["fn"]), *(read(children[str(i)]) for i in explicit)))
        declaration = fn.get("declaration")
        if "numeral" in node:
            if len(explicit) != 1 or not node["numeral"].isdecimal():
                raise Unsupported("invalid numeral evidence")
            literal = self.nodes[children[str(explicit[0])]]
            if (literal["kind"], literal.get("type"), literal.get("value")) != ("literal", "Nat", node["numeral"]):
                raise Unsupported("numeral disagrees with its literal argument")
            return Expr(node["numeral"])
        if not explicit and node.get("atom") in SETS:
            return Expr(node["atom"])
        entry = self.declarations.get(declaration, {})
        if entry.get("functionProjection") and explicit:
            # Lean can reduce a function coercion to the registered field.
            args = tuple(read(children[str(i)]) for i in explicit)
            return Expr("@", args) if len(args) > 1 else args[0]
        cast = node.get("coercion")
        if cast:
            owner, arity = cast["operand"], cast["arguments"]
            if not 0 <= owner < arity <= len(node["argumentModes"]) or [i for i in explicit if i < arity] != [owner]:
                raise Unsupported("incomplete coercion evidence")
            operand = read(children[str(owner)])
            if cast["function"]:
                info = entry.get("functionCoercion")
                if info and (info["operand"], info["arguments"]) != (owner, arity):
                    raise Unsupported("inconsistent function coercion")
                if len(explicit) == 1:
                    return Expr("function-coercion", (operand,))
                return Expr("@", (operand, *(read(children[str(i)]) for i in explicit[1:])))
            embedded = Expr("embedding", (operand,))
            if arity == len(node["argumentModes"]):
                return embedded
            if explicit[1:] == list(range(arity, len(node["argumentModes"]))):
                return Expr("@", (embedded, *(read(children[str(i)]) for i in explicit[1:])))
            raise Unsupported("unresolved arguments after a value coercion")
        # Core logical constructors can be emitted by the formula extractor
        # before delaboration, so there may be no printed operator frame.
        if declaration in _LOGIC and len(explicit) == (1 if declaration == "Not" else 2):
            return Expr(_LOGIC[declaration], tuple(read(children[str(i)], True) for i in explicit))
        if declaration == "Exists" and len(explicit) == 1:
            predicate = self.nodes[children[str(explicit[0])]]
            if predicate["kind"] == "lambda":
                if predicate["binder"]["kind"] == "hyp":
                    # Proof witnesses have a proposition as their type. Preserve
                    # the quantifier and its scope, even for an implicit use.
                    var, body = scope(predicate, True)
                    domain = read(predicate["children"]["domain"], True)
                    return Expr("∃", (Expr("typed", (var, domain)), body))
                return quantified("∃", predicate)
            # Exists accepts a predicate variable as well as a lambda.
            # Compact graphs omit the implicit domain. In that case let
            # the predicate determine it, as in the original application.
            if explicit == [1] and len(node["argumentModes"]) == 2 and predicate["kind"] == "binding":
                var = Expr(fresh("x"))
                witness = Expr("typed", (var, read(children["0"]))) if "0" in children else var
                body = Expr("@", (read(predicate["id"]), var))
                return Expr("∃", (witness, body))
        if not notation or declaration in notation.invalid:
            raise Unsupported("missing valid operator evidence")
        choices = notation.layouts.get(declaration, ())
        if (not choices
                and declaration not in names.values() and declaration in self.declarations):
            entry = self.declarations[declaration]
            slots = [i for i, b in enumerate(entry["signature"]["binders"]) if b.get("explicit")]
            # A projection supplied by an instance or a single receiver is
            # an ordinary named application. A callable field with further
            # arguments still needs the function-projection evidence above.
            projection_ok = (entry["projection"] is None or len(slots) == 1
                             or "instance" in node["argumentModes"])
            if (slots == explicit and projection_ok
                    and not entry.get("functionCoercion") and not entry.get("eliminationRule")):
                if not explicit:
                    return Expr(declaration)
                args = tuple(read(children[str(i)]) for i in explicit)
                application = Expr("@", (Expr(declaration), *args))
                if not path.startswith("display/law"):
                    if law := self._single_law(entry["signature"], args, notation):
                        return Expr("single-law", (application, law))
                return application
        # Flattened Lean applications may continue past a declaration's
        # telescope. Only peel a suffix of explicit arguments after a
        # saturated head. Keep the result grouped as a function.
        arity = len(entry["signature"]["binders"]) if entry else len(node["argumentModes"])
        supplied = len(node["argumentModes"])
        if choices and supplied < arity and not explicit:
            # A bare operator passed as a function. Eta-expand only if
            # the checked frame uses every remaining (explicit) slot once.
            slots = [i for i, b in enumerate(entry["signature"]["binders"]) if b.get("explicit")]
            if slots == list(range(supplied, arity)) and len(choices) == 1:
                op, = choices
                if not op.roles and op.routes == tuple(((i,), ()) for i in slots):
                    variables = tuple(Expr(fresh(f"x_{i}")) for i in range(1, len(slots) + 1))
                    operands = dict(zip(op.operands, variables))
                    body = _checked_expression(op, lambda a, b: operands[a, b])
                    return Expr("lambda", (*variables, body))
        trailing = list(range(arity, supplied))
        head = node
        if choices and trailing and arity and all(i in explicit for i in trailing):
            head = dict(node, argumentModes=node["argumentModes"][:arity])
        matches = [(candidate, paths) for candidate in choices
                   if (paths := self._paths(head, candidate)) is not None]
        # A nested frame can account for more checked heads than the
        # generic frame. Never break ties between incomparable readings.
        if len(matches) > 1:
            def heads(op):
                return {route[:i] for route, _ in op.routes for i in range(1, len(route))}
            matches = [(op, paths) for op, paths in matches
                       if not any(heads(op) < heads(other) for other, _ in matches)]
        if len(matches) != 1:
            raise Unsupported("no unique checked layout for " + str(declaration))

        (op, targets), = matches
        values = {}
        opened = {}
        for i, target in enumerate(targets):
            role = op.roles[i] if op.roles else "argument"
            if role == "argument":
                value = read(target)
            else:
                binding = self.nodes[target]
                if binding["kind"] != "lambda":
                    raise Unsupported("missing checked lambda")
                if target not in opened:
                    opened[target] = scope(binding)
                var, body = opened[target]
                value = (read(binding["children"]["domain"]) if role == "domain"
                         else var if role == "binder" else body)
            values[op.operands[i]] = value
        result = _checked_expression(op, lambda a, b: values[a, b])
        if head is not node:
            return Expr("@", (result, *(read(children[str(i)]) for i in trailing)))
        return result


class ProofExpressions:
    """Follow a cited fact by its proof occurrence, never by a formula search."""

    def __init__(self, graph, binders, declarations, scopes):
        self.goal = scopes[0]["goal"]
        self.established = scopes[0]["establishedBy"]
        self.local = {ref: value for scope in scopes[1:] for ref, value in scope["assumptions"].items()}
        self.lambda_paths = {n["binder"]["id"]: n["id"] for n in graph["nodes"] if n["kind"] == "lambda"}
        self.outer = set()
        path = "root"
        for _ in binders:
            self.outer.add(path)
            path += "/body"
        self.data = {n["id"]: n for n in graph["dataNodes"]}
        self.results = graph.get("resultExpressions", ())
        self.nodes = {n["id"]: n for n in graph["nodes"]}
        self.expected = {a["source"]: (a["type"], a["expectedExpression"])
                         for n in graph["nodes"] for a in n.get("arguments", ())
                         if a.get("defeq") and "expectedExpression" in a}
        self.expected.update({n["source"]: (n["expectedType"], n["expectedExpression"])
                              for n in graph["dataNodes"] if n.get("defeq") and "expectedExpression" in n})
        self.binders = {n["id"]: n["binder"]
                        for part in ("nodes", "dataNodes") for n in graph[part] if "binder" in n}
        self.declarations = declarations
        self.roots, self.statement = statement_roots(graph, binders, declarations)
        self.hypotheses = {f"root/a{i}": b for i, b in enumerate(
            (b for b in binders if b["kind"] in {"class", "hyp"}), 1)}

    def local_origin(self, source, formula, consumer):
        scope = source.rsplit("/", 1)[0]
        if self.local[source] != formula or not consumer["id"].startswith(scope + "/"):
            raise Unsupported("local premise outside consumer scope")
        origin = consumer["graphOccurrences"][0]
        owner = self.nodes.get(origin, {})
        candidates = set()
        for arg in owner.get("arguments", ()):
            child = self.nodes.get(arg.get("source"), {})
            binding = self.lambda_paths.get(child.get("binding"))
            if (binding and binding not in self.outer and origin.startswith(binding + "/body")
                    and not child.get("arguments") and child.get("result") == formula
                    and arg.get("type") == formula):
                candidates.add(child["id"])
        if len(candidates) == 1:
            return candidates.pop()
        # A compressed step can consume an application of the hypothesis
        # itself or contain its use inside another premise. Require a real
        # binding edge under this consumer, never just a matching name.
        owners = set()
        for path, child in self.nodes.items():
            if path != origin and not path.startswith(origin + "/"):
                continue
            binding = self.lambda_paths.get(child.get("binding"))
            if binding and binding not in self.outer and (origin + "/").startswith(binding + "/body/"):
                if self.nodes[binding]["binder"]["type"] == formula:
                    owners.add(binding)
        if len(owners) != 1:
            raise Unsupported("no unique local proof argument")
        return owners.pop()

    def resolve(self, source, formula, steps, consumer):
        if source in self.hypotheses:
            b = self.hypotheses[source]
            if b["id"] in self.roots and b["type"] == formula:
                return self.statement, self.roots[b["id"]], None, None
            raise Unsupported("no checked hypothesis root")
        step = steps.get(source)
        if source in self.local:
            origin = self.local_origin(source, formula, consumer)
        elif step and step.get("graphOccurrences"):
            origin = step["graphOccurrences"][0]
        else:
            raise Unsupported("no unique source step")
        node = self.nodes.get(origin)
        if (node and step and step["kind"] == "conversion" and node.get("proofValue")
                and node.get("dataDomain") in self.data and node["binder"]["type"] == formula):
            path = node["dataDomain"]
            return StatementTree(self.data, self.names_at(origin), self.declarations), path, path, None
        if step and step["kind"] == "conjuncts" and len(step["premises"]) == 1:
            premise = step["premises"][0]
            parts = step["conclusions"]
            parent = premise["establishedBy"]
            if len(parts) == 2 and parts.count(formula) == 1 and parent in steps and steps[parent]["kind"] != "conjuncts":
                tree, root, owner, index = self.resolve(parent, premise["formula"], steps, consumer)
                conjunction = tree.nodes[root]
                links = conjunction.get("children", {})
                if (conjunction["kind"] == "application" and tree.nodes[links["fn"]].get("declaration") == "And"
                        and len(conjunction["argumentModes"]) == 2):
                    return tree, links[str(parts.index(formula))], owner, index
        # The result type of a lambda has a checked domain with display
        # metadata (numerals and coercions) absent from raw data nodes.
        domain = source in self.local and node and node["kind"] == "lambda"
        if node and (domain or node["result"] == formula):
            index = node.get("resultExpression")
        elif step and step["kind"] == "conversion" and origin in self.expected and self.expected[origin][0] == formula:
            index = self.expected[origin][1]
        elif source == self.established and formula == self.goal and None in self.roots:
            # A final specialization can close the declared target even when
            # the proof occurrence itself still has a universally quantified type.
            return self.statement, self.roots[None], None, None
        else:
            raise Unsupported("step transforms its checked conclusion")
        if type(index) is not int or not 0 <= index < len(self.results):
            raise Unsupported("no checked result tree")
        nodes = {n["id"]: n for n in self.results[index]}
        path = "display/result"
        if domain:
            root = nodes.get(path, {})
            if root.get("kind") != "forall" or root["binder"]["type"] != formula:
                raise Unsupported("local domain disagrees with its binder")
            path = root["children"]["domain"]
        return StatementTree(nodes, self.names_at(origin), self.declarations), path, origin, index

    def names_at(self, origin):
        # Only the body of a binder sees its variable. A sibling's binder
        # must neither supply a variable nor force an unrelated renaming.
        names = dict(self.statement.names) if self.statement else {}
        parent = origin
        while "/" in parent:
            parent, _, role = parent.rpartition("/")
            if role == "body" and parent in self.binders:
                binder = self.binders[parent]
                names[binder["id"]] = binder["name"]
        return names
