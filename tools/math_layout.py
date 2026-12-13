"""Mathematical view of scoped, typed facts. Presentation never dispatches on theorem names."""

import re
from collections import Counter
from contextlib import contextmanager
from contextvars import ContextVar
from itertools import groupby

from proof_expr import Expr, Unsupported, _checked_expression, parse
from expression_graph import ProofExpressions, statement_roots
from graph_proof import body_deductions
from induction import checked_induction, project_induction
from local_proof import check_block, split_proposition, step_premises
from proof_optimization import (calculation_chains, common_local_facts, mark_refutations, scalar_relation,
                                share_deductions, shared_closed_facts)
from proof_coverage import compound_arguments, compound_premises, coverage_gaps
from notation import (BIG_OPERATORS, DELIMITERS, FUNCTIONS, FUNCTION_LAYOUT, IDENTIFIER, INFIX, LOGICAL,
                      POSTFIX, PREDICATES, SCALAR_STRUCTURES, SETS, STRUCTURE_BUNDLES, STRUCTURE_ELEMENTS,
                      STRUCTURE_PROPERTIES, STRUCTURE_RELATIONS, STRUCTURES, TYPE_ARROWS)
from mathlib_labels import documented_function_families, documented_structures, short_doc, source_note, source_words
from operator_layouts import binder_symbol, checked_layout
from type_names import documented_type_name


notation_book = ContextVar("notation_book", default=None)
checked_notation = ContextVar("checked_notation", default=None)
type_name_book = ContextVar("type_name_book", default={})
operator_layout_book = ContextVar("operator_layout_book", default={})
notation_audit = ContextVar("notation_audit", default=None)
_LEAK_MARK = re.compile(r"\ue000(\d+)\ue001")
_CARRIER = re.compile(r"(?:Type|Sort)(?: [^\W\d]\w*)?")
_SUBSCRIPT = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
_INSTANCE_ARGUMENTS = re.compile(r"(?<![\w.])(" + IDENTIFIER + r")\[([^\[\]]+)\]")
_UNDERLYING_MAP = r"\operatorname{underlying\,map}"


class NotationAudit:
    """Mark technical fragments during layout and diagnose only emitted ones."""

    def __init__(self):
        self.reasons = []
        self.markers = {}

    def mark(self, rendered, reason):
        if reason not in self.markers:
            self.markers[reason] = len(self.reasons)
            self.reasons.append(reason)
        return f"\ue000{self.markers[reason]}\ue001{rendered}"

    def finish(self, paper):
        section, citation = "statement", ""
        found = {}
        for marked in paper.splitlines():
            line = _LEAK_MARK.sub("", marked)
            if line in {"**Notation**", "**Proof**", "**Partial proof**", "**Referenced results**"}:
                section = line.strip("*").lower()
                citation = ""
            elif section == "referenced results" and (match := re.match(r"\*\*\[(L\d+)\]\*\*", line)):
                citation = f" [{match[1]}]"
            for match in _LEAK_MARK.finditer(marked):
                found[(section + citation, self.reasons[int(match[1])])] = None
        return _LEAK_MARK.sub("", paper), [f"{section}: {reason}" for section, reason in found]


def notation_leak(rendered, reason):
    audit = notation_audit.get()
    return audit.mark(rendered, reason) if audit else rendered


def unparen(s):
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, ch in enumerate(s):
            depth += (ch == "(") - (ch == ")")
            if depth == 0:
                break
        if i != len(s) - 1:
            break
        s = s[1:-1].strip()
    return s


def split_at(s, ops):
    depth = 0
    for i, ch in enumerate(s):
        if depth == 0:
            for op in ops:
                if s.startswith(op, i):
                    return s[:i], op.strip(), s[i + len(op):]
        depth += (ch in "([{⟨⟦⌊⌈") - (ch in ")]}⟩⟧⌋⌉")
    return None


def arithmetic(s):
    variables = set(re.findall(r"\w+", s))
    notation = checked_notation.get()
    return parse(s, variables, plain=True, checked=notation.operators(s) if notation else ())


SIGNS = {"=>": r"\Rightarrow", "<=>": r"\Longleftrightarrow", "∧": r"\land",
         "∨": r"\lor", "≤": r"\le", "<": "<", "=": "=", "→": r"\to"}


def atom(s, *, bound=False):
    book = notation_book.get()
    def variable(rendered):
        return book.variable(s, rendered) if book else rendered
    if book and s in book.locals:
        return book.locals[s]
    if not bound and s in SETS:
        if s in {"Type", "Sort"}:
            return notation_leak(SETS[s], "Lean universe expression")
        return SETS[s]
    if len(s) == 1 or s.isdecimal():
        return variable(s) if s.isalpha() else s
    if match := re.fullmatch(r"_([^\W\d_])(?:_([0-9]+))?", s):
        char, suffix = match.groups()
        return variable(char + ("_{" + suffix + "}" if suffix else ""))
    if book and not bound:
        name, entry = book.lookup(s)
        if entry:
            if entry.get("functionCoercion"):
                return _UNDERLYING_MAP
            if (entry["projection"] is not None and name not in book.source_names
                    and name not in book.documented_roles and name not in book.symbols):
                return r"\pi_{" + str(entry["projection"]) + "}"
            marker = book.marker(name, entry)
            if entry.get("eliminationRule"):
                return notation_leak(marker, "unrecovered elimination rule")
            return marker
    if "." in s and not bound:
        return notation_leak(r"\mathit{" + s.replace("_", r"\_") + "}", "unresolved name " + s)
    if match := re.fullmatch(r"([^\W\d_])(?:_([0-9]+)|([₀-₉]+))", s):
        base, digits, unicode_digits = match.groups()
        digits = digits or unicode_digits.translate(_SUBSCRIPT)
        return variable(base + "_{" + digits + "}")
    if match := re.fullmatch(r"(.+?)(['′]+)", s):
        base, primes = match.groups()
        return variable(atom(base) + "^{" + r"\prime" * len(primes) + "}")
    if match := re.fullmatch(r"(.+?)([✝†]+)([⁰¹²³⁴⁵⁶⁷⁸⁹]*)", s):
        base, marks, suffix = match.groups()
        digits = suffix.translate(str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789"))
        return variable(atom(base) + "^{" + r"\prime" * len(marks) + "}"
                        + (f"_{{{digits}}}" if digits else ""))
    return variable(r"\mathit{" + s.replace("_", r"\_") + "}")


def type_family(typ):
    codomain = unparen(typ)
    initial = codomain
    while parts := split_at(codomain, (" → ",)):
        codomain = unparen(parts[2])
    return codomain != initial and _CARRIER.fullmatch(codomain)


@contextmanager
def scoped_notation(binders=(), *, fresh=False):
    book = notation_book.get()
    if not book:
        yield
        return
    outer = book.locals
    book.locals = {} if fresh else dict(outer)
    outer_classes = book.local_classes
    book.local_classes = {} if fresh else dict(outer_classes)
    binders = tuple(binders)
    outer_families = book.function_families
    shadowed = {binder["name"] for binder in binders}
    book.function_families = {} if fresh else {n: r for n, r in outer_families.items() if n not in shadowed}
    book.function_families.update(documented_function_families(binders, book.declarations))
    outer_formulas = book.projection_formulas
    book.projection_formulas = {} if fresh else dict(outer_formulas)
    outer_terms = book.projection_terms
    book.projection_terms = {} if fresh else dict(outer_terms)
    try:
        for binder in binders:
            name, typ = binder["name"], binder["type"]
            if binder.get("kind") == "class" or binder.get("classParameter"):
                book.local_classes[name] = (binder.get("id", name), typ)
            else:
                book.local_classes.pop(name, None)
            book.locals[name] = (book.variable(name, "F") if len(name) > 1 and type_family(typ)
                                 else atom(name, bound=True))
            records = binder.get("projectionSymbols", ())
            if records:
                known = {record["projection"]: (pattern, record) for record in reversed(records)
                         if (pattern := projection_pattern(record))}
                for record in records:
                    source = unparen(" ".join(record["observed"].split()))
                    if record["projection"] not in known:
                        reading = (None, {})
                    else:
                        pattern, template = known[record["projection"]]
                        operands = {template["operands"][i]: record["observedOperands"][j]
                                    for i, j in zip(template["projectionOrder"], record["projectionOrder"])}
                        reading = (pattern, operands)
                    if source in book.projection_formulas and book.projection_formulas[source] != reading:
                        reading = (None, {})
                    book.projection_formulas[source] = reading
                    try:
                        parsed = arithmetic(source)
                    except Unsupported:
                        continue
                    if parsed in book.projection_terms and book.projection_terms[parsed] != reading:
                        reading = (None, {})
                    book.projection_terms[parsed] = reading
        yield
    finally:
        book.locals = outer
        book.local_classes = outer_classes
        book.function_families = outer_families
        book.projection_formulas = outer_formulas
        book.projection_terms = outer_terms


@contextmanager
def scoped_proof_instances(graph, binders):
    book = notation_book.get()
    if not book:
        yield
        return
    aliases = dict(book.local_classes)
    nodes = {node["id"]: node for node in graph.get("nodes", ())}
    path = "root"
    for declared in binders:
        node = nodes.get(path, {})
        if node.get("kind") != "lambda":
            break
        binder = node["binder"]
        local = aliases.get(declared["name"])
        if local and local[1] == binder["type"]:
            name = binder["name"]
            aliases[name] = local if name not in aliases or aliases[name] == local else None
        path += "/body"
    outer = book.local_classes
    book.local_classes = aliases
    try:
        yield
    finally:
        book.local_classes = outer


def proof_condition(e):
    if e.op == "ascribed" and e.args[0].op == "omitted-proof":
        return e.args[1]
    return None


def has_structure(subject, noun):
    article = "an" if noun[0] in "aeiou" else "a"
    return subject + rf"\text{{ is {article} {noun}}}"


def structure_clause(name, arguments):
    if len(arguments) == 1:
        subject, = arguments
        if name in STRUCTURE_PROPERTIES:
            return subject + rf"\text{{ {STRUCTURE_PROPERTIES[name]}}}"
        if name in STRUCTURES:
            return has_structure(subject, STRUCTURES[name])
        if name in STRUCTURE_ELEMENTS:
            return STRUCTURE_ELEMENTS[name] + r"\in " + subject + r"\text{ is distinguished}"
        if name in STRUCTURE_RELATIONS:
            return STRUCTURE_RELATIONS[name] + subject
    if len(arguments) == 2 and name in SCALAR_STRUCTURES:
        scalars, carrier = arguments
        return has_structure(carrier, SCALAR_STRUCTURES[name]) + r"\text{ over }" + scalars
    return None


def finite_fold(operator, domain, summand):
    def symbols(expr):
        yield expr.op
        for child in expr.args:
            yield from symbols(child)

    used = set(symbols(domain)) | set(symbols(summand))
    if book := notation_book.get():
        used.update(book.locals)
    index = "i"
    suffix = 0
    while index in used:
        suffix += 1
        index = f"i_{suffix}"
    index = Expr(index)
    bound = Expr("∈", (index, domain))
    return math_expr(Expr(operator, (bound, Expr("@", (summand, index)))))


def operator_layout(name, operands, frame=()):
    configured = operator_layout_book.get().get(name)
    if configured and configured[1] == len(operands):
        return configured[0], configured[2]
    return checked_layout(frame)


def render_operator(layout, operands):
    style, symbol = layout
    values = [math_expr(arg) for arg in operands]
    if style == "delimiters":
        left, right = symbol
        return r"\left" + left + " " + values[0] + r" \right" + right
    if style == "function":
        return symbol + r"\left(" + ", ".join(values) + r"\right)"
    groups = [r"\left(" + value + r"\right)" if arg.args else value
              for arg, value in zip(operands, values)]
    if style == "superscript":
        return groups[0] + r"^{\mathrm{" + symbol + "}}"
    if style == "infix":
        return groups[0] + r" \mathbin{" + symbol + "} " + groups[1]
    return symbol + " " + r"\,".join(groups)


def checked_map_expression(entry, args):
    action = entry.get("mapAction")
    if not action:
        return None
    if len(args) != sum(b.get("explicit", False) for b in entry["signature"]["binders"]):
        return None
    operands = tuple(args[i] for i in action["operands"])
    if action["kind"] == "composition":
        return Expr("∘", operands)
    return Expr("map-" + action["kind"], operands)


def named_type_application(label, operands):
    name = r"\operatorname{" + label.replace(" ", r"\,") + "}"
    args = ", ".join(math_expr(operand, type_context=True) for operand in operands)
    return name + (r"\left(" + args + r"\right)" if args else "")


def type_result(entry):
    signature = entry["signature"]
    if "typeResult" in signature:
        return signature["typeResult"]
    return signature["body"].partition(" ")[0] in {"Type", "Sort"}


def binder_domain(name, domain, typ):
    separator = r"\colon " if domain and domain.op in {"→", "Π"} else r"\in "
    bound = name + (separator + typ if domain else "")
    if domain and domain.op == "Type" and not domain.args:
        bound = r"\text{set }" + name
    elif domain and domain.op == "@" and len(domain.args) == 2 and (book := notation_book.get()):
        # A structure used as a binder domain names the type of the
        # variable. A sentence about its carrier cannot follow membership.
        fn, carrier = domain.args
        if not fn.args and fn.op not in book.locals:
            key, entry = book.lookup(fn.op)
            if entry and entry["class"] and type_result(entry) and (label := book.named_structures.get(key)):
                bound = name + r"\colon " + named_type_application(label, (carrier,))
    return bound


def binding_expression(e):
    # The variable is in scope only in the lambda body. Evaluate domains,
    # filters, measures and other surrounding arguments in the outer context.
    declaration, *parts = e.args
    variable = parts[0].args[0].op
    domain = next((part.args[0] for part in parts if part.op == "domain"), None)
    typ = math_expr(domain, type_context=True) if domain else ""
    marker = e.frame[0].strip("(").strip()
    if marker == "{" and e.frame[-1].rstrip(") ") == "}" and e.frame[-2].lstrip(") ") in {"|", "//"}:
        if [p.op for p in parts] not in (["binder", "body"], ["binder", "domain", "body"]):
            raise Unsupported("unsupported set comprehension")
        with scoped_notation(({"name": variable, "type": domain.op if domain else ""},)):
            bound = atom(variable, bound=True) + (r"\in " + typ if domain else "")
            return r"\bigl\{" + bound + r"\mid " + math_expr(parts[-1].args[0]) + r"\bigr\}"
    symbol = binder_symbol(marker)
    if not symbol or e.frame[-1].strip(") "):
        raise Unsupported("unknown checked binder layout for " + declaration.op)
    before, after = [], []
    body = None
    for part, token in zip(parts[1:], e.frame[1:]):
        arg, = part.args
        token = token.lstrip(") ")
        if part.op == "domain":
            if token != ":":
                raise Unsupported("unknown binder domain separator")
        elif part.op == "body":
            if token not in {",", "=>", "⇒", "."}:
                raise Unsupported("unknown binder body separator")
            with scoped_notation(({"name": variable, "type": domain.op if domain else ""},)):
                name = atom(variable, bound=True)
                body = math_expr(arg)
        else:
            value = math_expr(arg)
            (before if body is None else after).append((token, value))
    if body is None:
        raise Unsupported("missing checked binder body")
    if marker[0] in "∫∮" and len(after) == 1 and after[0][0] == "∂":
        if any(token != "in" for token, _ in before):
            raise Unsupported("unknown integral restriction")
        region = "_{" + ", ".join(v for _, v in before) + "}" if before else ""
        return (symbol + region + r" \left(" + body + r"\right)\,\mathrm{d}"
                + after[0][1] + r"\left(" + name + r"\right)")
    if after:
        raise Unsupported("unsupported operands after a binding expression")
    bound = binder_domain(name, domain, typ)
    for token, value in before:
        if token == "∂" and marker[0] in "∀∃∄":
            symbol += "_{" + value + "}"
        elif re.fullmatch(r"[a-zA-Z]+", token):
            bound += r"\;\text{" + token + r"}\;" + value
        elif token in INFIX:
            bound += " " + INFIX[token][1] + " " + value
        else:
            raise Unsupported("unknown binding operand separator")
    if marker[0] in "∑∏⋃⋂":
        return symbol + "_{" + bound + r"} \bigl(" + body + r"\bigr)"
    return symbol + " " + bound + r",\quad \bigl(" + body + r"\bigr)"


def math_expr(e, *, type_context=False):
    if e.op == "single-law":
        application, law = e.args
        name = application.args[0].op
        book = notation_book.get()
        if (not book or name in book.source_names or name in book.documented_roles
                or name in operator_layout_book.get() or name in type_name_book.get()):
            return math_expr(application, type_context=type_context)
        return math_expr(law, type_context=type_context)
    if e.op == "checked-binder":
        return binding_expression(e)
    if e.op in {"checked-operator", "checked-type"}:
        declaration, *operands = e.args
        name = declaration.op
        if e.op == "checked-type":
            label = type_name_book.get().get(name)
            if not label:
                book = notation_book.get()
                entry = book.declarations.get(name) if book else None
                if not entry or name not in book.source_names and name not in book.documented_roles:
                    raise Unsupported(f"missing mathematical type name for checked declaration {name}")
                marker = book.marker(name, entry)
                values = ", ".join(math_expr(arg, type_context=True) for arg in operands)
                return marker + r"\left(" + values + r"\right)"
            return named_type_application(label, operands)
        if layout := operator_layout(name, operands, e.frame):
            return render_operator(layout, operands)
        book = notation_book.get()
        entry = book.declarations.get(name) if book else None
        if entry and (mapping := checked_map_expression(entry, operands)):
            return math_expr(mapping, type_context=type_context)
        if entry and not entry.get("eliminationRule") and (
                entry.get("equation") or short_doc(entry.get("doc")) or book.definition_link(name, entry)
                or name in book.source_names):
            book.checked_operations.add(name)
            marker = book.marker(name, entry)
            values = ", ".join(math_expr(arg) for arg in operands)
            return marker + r"\left(" + values + r"\right)"
        raise Unsupported("missing mathematical layout for checked declaration " + name)
    if (book := notation_book.get()) and (matched := book.projection_terms.get(e)):
        return projection_reading(matched)
    if type_context and (e.op in {"Type", "Sort"} or
                         e.op == "@" and e.args[0].op in {"Type", "Sort"}):
        return r"\text{sets}"
    if e.op == "map-identity":
        carrier = "_{" + math_expr(e.args[0], type_context=True) + "}" if e.args else ""
        return r"\operatorname{id}" + carrier
    if e.op == "universe":
        declaration, *levels = e.args
        name, entry = book.lookup(declaration.op) if book else (None, None)
        if not entry or declaration.op in book.locals or entry["signature"].get("universeArity") != len(levels):
            raise Unsupported("missing checked levels for " + declaration.op)
        if type_context and (label := type_name_book.get().get(name)):
            if entry["class"]:
                book.named_structures.setdefault(name, label)
            head = named_type_application(label, ())
        else:
            head = math_expr(declaration, type_context=type_context)
        return "{" + head + "}_{" + ",".join(map(math_expr, levels)) + "}"
    if not e.args:
        if e.op == "omitted-proof":
            raise Unsupported("a hidden proof argument needs its proposition")
        if book and e.op not in book.locals:
            name, entry = book.lookup(e.op)
            if entry:
                if type_context and type_result(entry) and (label := type_name_book.get().get(name)):
                    return named_type_application(label, ())
                if mapping := checked_map_expression(entry, ()):
                    return math_expr(mapping)
        return atom(e.op)
    if e.op == "map-inverse":
        operand, = e.args
        value = math_expr(operand)
        if operand.args:
            value = r"\left(" + value + r"\right)"
        return value + "^{-1}"
    if e.op == "@":
        fn, *args = e.args
        if fn.op == "lambda" and len(fn.args) == 2 and args == [fn.args[0]] and not args[0].args:
            # The argument has the binder's own name, so opening this lambda requires no renaming.
            body = fn.args[1]
            rendered = math_expr(body, type_context=type_context)
            return r"\left(" + rendered + r"\right)" if body.args else rendered
        book = notation_book.get()
        if not fn.args and not (book and fn.op in book.locals) and (
            fn.op in STRUCTURES or fn.op in STRUCTURE_PROPERTIES or fn.op in STRUCTURE_ELEMENTS
            or fn.op in STRUCTURE_RELATIONS or fn.op in SCALAR_STRUCTURES
        ):
            if clause := structure_clause(fn.op, [math_expr(arg, type_context=True) for arg in args]):
                return clause
        name, entry = book.lookup(fn.op) if book and not fn.args and fn.op not in book.locals else (None, None)
        if entry and entry.get("functionProjection") and args:
            # The field is the checked action of this particular receiver.
            # Preserve the application even when it reduces to a constant.
            return math_expr(args[0] if len(args) == 1 else Expr("@", tuple(args)),
                             type_context=type_context)
        if (type_context and entry and name in book.descriptive and entry["signature"]["body"] == "Prop"
                and len(args) == sum(b.get("explicit", False) for b in entry["signature"]["binders"])):
            return book.marker(name, entry) + r"\left(" + ", ".join(map(math_expr, args)) + r"\right)"
        if type_context and entry and (label := type_name_book.get().get(name)):
            explicit = [b for b in entry["signature"]["binders"] if b.get("explicit")]
            if not any(proof_condition(arg) for arg in args) and len(explicit) == len(args):
                if entry["class"]:
                    book.named_structures.setdefault(name, label)
                    if len(args) == 1:
                        return has_structure(math_expr(args[0], type_context=True), label)
                    return named_type_application(label, args)
                if type_result(entry):
                    return named_type_application(label, args)
        if type_context and entry and len(args) == 1 and not proof_condition(args[0]):
            role = book.documented_roles.get(name)
            explicit = [b for b in entry["signature"]["binders"] if b.get("explicit")]
            if role and (entry["class"] or role[1] == "property") and len(explicit) == 1:
                label, kind = role
                book.named_structures.setdefault(name, label)
                carrier = math_expr(args[0], type_context=True)
                return (carrier + r"\text{ has " + label + "}" if kind == "property"
                        else has_structure(carrier, label))
        if entry and not entry["class"] and all(not proof_condition(arg) for arg in args):
            if name in book.frames and len(args) == 2 and name not in operator_layout_book.get():
                left, right = book.frames[name]
                return (r"\left" + left + math_expr(args[0]) + ", " + math_expr(args[1])
                        + r"\right" + right)
            explicit = [b for b in entry["signature"]["binders"] if b.get("explicit")]
            if len(explicit) == len(args) and (layout := operator_layout(name, args)):
                return render_operator(layout, args)
            if mapping := checked_map_expression(entry, args):
                return math_expr(mapping, type_context=type_context)
        if (entry and entry["projection"] is not None and not entry.get("functionCoercion")
                and book.definition_link(name, entry)):
            result = book.marker(name, entry)
        else:
            result = math_expr(fn, type_context=type_context and fn.op == "universe")
        if fn.args and fn.op != "universe":
            result = r"\left(" + result + r"\right)"
        values, conditions = [], []
        for arg in args:
            if condition := proof_condition(arg):
                conditions.append(math_expr(condition))
            else:
                values.append(math_expr(arg, type_context=type_context))
        if values:
            result += r"\left(" + ",".join(values) + r"\right)"
        if conditions:
            result = r"\left." + result + r"\right|_{" + r",\;".join(conditions) + "}"
        return result
    if e.op == "tuple":
        return r"\left(" + ",".join(map(math_expr, e.args)) + r"\right)"
    if e.op in {"angle", "record"}:
        if e.op == "angle" and len(e.args) == 2:
            value, evidence = e.args
            if condition := proof_condition(evidence):
                return r"\left." + math_expr(value) + r"\right|_{" + math_expr(condition) + "}"
        return r"\left\langle " + ",".join(map(math_expr, e.args)) + r" \right\rangle"
    if e.op == "ascribed":
        value, typ = e.args
        if value.op == "omitted-proof":
            return notation_leak(r"\underbrace{h}_{\text{proof of }\;" + math_expr(typ) + "}",
                                 "hidden proof argument")
        return r"\left(" + math_expr(value) + r"\colon " + math_expr(typ) + r"\right)"
    if e.op == "named":
        name, value = map(math_expr, e.args)
        return name + " = " + value
    if e.op == "finite-set":
        return r"\left\{" + ",".join(map(math_expr, e.args)) + r"\right\}"
    if e.op == "unordered-interval":
        left, right = map(math_expr, e.args)
        endpoints = r"\left(" + left + "," + right + r"\right)"
        return r"\left[\min" + endpoints + r",\max" + endpoints + r"\right]"
    if e.op == "congruence":
        left, right, modulus = map(math_expr, e.args)
        return left + r" \equiv " + right + r"\pmod{" + modulus + "}"
    if e.op == "typed":
        var, ty = e.args
        return math_expr(var) + r"\colon " + math_expr(ty, type_context=True)
    if e.op == "list":
        return r"\left[" + ",".join(map(math_expr, e.args)) + r"\right]"
    if e.op in {"index", "index?", "index!"}:
        collection, index = map(math_expr, e.args)
        if e.op == "index":
            rendered = "{" + collection + "}_{" + index + "}"
            head, parameter = e.args
            if (book and not head.args and not parameter.args and head.op not in book.locals
                    and parameter.op in book.local_classes):
                _, entry = book.lookup(head.op)
                if entry and any(b["kind"] == "class" for b in entry["signature"]["binders"]):
                    return notation_leak(rendered, "cannot identify the selected instance of " + head.op)
            return rendered
        mode = "option" if e.op == "index?" else "default"
        return r"\operatorname{get}_{\mathrm{" + mode + r"}}\left(" + collection + "," + index + r"\right)"
    if e.op in BIG_OPERATORS:
        index, term = e.args
        index, body = math_expr(index), math_expr(term)
        if term.op in INFIX and INFIX[term.op][0] < INFIX["*"][0]:
            body = r"\left(" + body + r"\right)"
        return BIG_OPERATORS[e.op] + "_{" + index + "} " + body
    if e.op == "filtered-index":
        index, predicate = map(math_expr, e.args)
        return r"\substack{" + index + r" \\ " + predicate + "}"
    if e.op == "delimited":
        token, argument = e.args
        _, left, right = DELIMITERS[token.op]
        return r"\left" + left + " " + math_expr(argument) + r" \right" + right
    if e.op in {"postfix", "polynomial-ring", "cardinality"}:
        argument = e.args[-1]
        content = math_expr(argument)
        if e.op == "cardinality":
            return r"\left| " + content + r" \right|"
        if argument.op in INFIX or argument.op == "negative":
            content = r"\left(" + content + r"\right)"
        return content + (POSTFIX[e.args[0].op] if e.op == "postfix" else "[X]")
    if e.op == "projection":
        index, value = map(math_expr, e.args)
        return r"\pi_{" + index + r"}\left(" + value + r"\right)"
    if e.op == "if":
        guard, yes, no = map(math_expr, e.args)
        return (r"\begin{cases}" + yes + r" & \text{if } " + guard + r" \\ " + no
                + r" & \text{otherwise}\end{cases}")
    if e.op == "bif":
        guard, yes, no = map(math_expr, e.args)
        return (r"\begin{cases}" + yes + " & " + guard + r"=\mathrm{true} \\ " + no + " & "
                + guard + r"=\mathrm{false}\end{cases}")
    if e.op == "if-proof":
        name, guard, yes, no = map(math_expr, e.args)
        return (r"\begin{cases}" + yes + r" & \text{if } " + name + r"\colon " + guard
                + r" \\ " + no + r" & \text{if } " + name + r"\colon \neg\bigl(" + guard + r"\bigr)\end{cases}")
    if e.op == "match":
        subject, *cases = e.args
        subject = math_expr(subject)
        rows = [math_expr(value) + " & " + subject + " = " + math_expr(pattern)
                for pattern, value in (case.args for case in cases)]
        return r"\begin{cases}" + r" \\ ".join(rows) + r"\end{cases}"
    if e.op == "let":
        name, value, body = map(math_expr, e.args)
        return r"\left. " + body + r" \right|_{" + name + "=" + value + "}"
    if e.op == "set":
        name, predicate = map(math_expr, e.args)
        return r"\bigl\{" + name + r"\mid " + predicate + r"\bigr\}"
    if e.op == "lambda":
        *binders, body = map(math_expr, e.args)
        domain = binders[0] if len(binders) == 1 else "(" + ",".join(binders) + ")"
        return domain + r"\mapsto " + body
    if e.op == "negative":
        inner, = e.args
        value = math_expr(inner)
        return "-" + (r"\left(" + value + r"\right)" if inner.op in INFIX else value)
    if e.op == "¬":
        return r"\neg\bigl(" + math_expr(e.args[0]) + r"\bigr)"
    if e.op == "embedding":
        return r"\iota\left(" + math_expr(e.args[0]) + r"\right)"
    if e.op == "function-coercion":
        operand, = e.args
        rendered = _UNDERLYING_MAP + r"\left(" + math_expr(operand) + r"\right)"
        if not book or len(book.function_coercions) != 1:
            return notation_leak(rendered, "function coercion has no unique registered declaration")
        if operand.op in {"record", "angle"}:
            return notation_leak(rendered, "function coercion on a construction needs a checked field")
        classes = {local for local in book.local_classes.values() if local is not None}
        if len({typ for _, typ in classes}) != len(classes) or None in book.local_classes.values():
            return notation_leak(rendered, "function coercion needs its selected local instance")
        return rendered
    if e.op == "×'" and e.args[0].op == "ascribed":
        variable, domain = map(math_expr, e.args[0].args)
        family = math_expr(e.args[1])
        if variable == "_":
            return domain + r" \times " + family
        return r"\sum_{" + variable + r"\in " + domain + "} " + family
    if e.op in {"∀", "∃", "Π", "Σ", "Σ'"}:
        *binders, body = map(math_expr, e.args)
        symbol = {"∀": r"\forall", "∃": r"\exists", "Π": r"\prod", "Σ": r"\sum", "Σ'": r"\sum"}[e.op]
        bound = ", ".join(binders)
        if e.op in {"Π", "Σ", "Σ'"}:
            return symbol + "_{" + bound + "} " + body
        return symbol + " " + bound + r",\quad \bigl(" + body + r"\bigr)"
    if e.op in LOGICAL:
        in_type = type_context or e.op == "→" or e.op in TYPE_ARROWS
        left, right = (math_expr(arg, type_context=in_type) for arg in e.args)
        return r"\bigl(" + left + " " + LOGICAL[e.op][1] + " " + right + r"\bigr)"
    if e.op in FUNCTIONS:
        if (book := notation_book.get()) and e.op in book.locals:
            return math_expr(Expr("@", (Expr(e.op), *e.args)))
        symbol = FUNCTIONS[e.op][1]
        style = FUNCTION_LAYOUT.get(e.op)
        if style == "infix":
            return math_expr(Expr(symbol, e.args))
        if style == "finite-fold":
            return finite_fold(symbol, *e.args)
        args = [math_expr(a) for a in e.args]
        if style == "radical":
            return symbol + "{" + args[0] + "}"
        if style == "binomial":
            return r"\binom{" + args[0] + "}{" + args[1] + "}"
        if style == "absolute":
            return r"\left| " + args[0] + r" \right|"
        if style == "natural-initial-segment":
            return r"\bigl([0," + args[0] + r")\cap\mathbb N\bigr)"
        if style == "image":
            function = args[0] if not e.args[0].args else r"\left(" + args[0] + r"\right)"
            return function + r"\left[" + args[1] + r"\right]"
        if style == "successor":
            return r"\left(" + args[0] + r" + 1\right)"
        if style == "negative-successor":
            return r"-\left(" + args[0] + r" + 1\right)"
        if style in {"factorial", "polynomial-ring", "opposite"}:
            value = args[0]
            if e.args[0].args:
                value = r"\left(" + value + r"\right)"
            return value + {"factorial": "!", "polynomial-ring": "[X]", "opposite": r"^{\mathrm{op}}"}[style]
        return symbol + r"\left(" + ",".join(args) + r"\right)"
    a, b = e.args
    if e.op == "▸":
        equality = math_expr(proof_condition(a) or a)
        return r"\operatorname{transport}_{" + equality + r"}\left(" + math_expr(b) + r"\right)"
    rank = {k: v[0] for k,v in INFIX.items()}
    def side(x, right):
        value = math_expr(x)
        if x.op == "checked-operator" and rank[e.op] > 2:
            layout = operator_layout(x.args[0].op, x.args[1:], x.frame)
            if layout and (layout[0] in {"infix", "prefix"} or e.op == "^" and layout[0] == "superscript"):
                return r"\left(" + value + r"\right)"
        if x.op in {"∀", "∃", "Π", "Σ", "Σ'", "lambda"}:
            return r"\left(" + value + r"\right)"
        if x.op == "negative" and e.op == "^":
            return r"\left(" + value + r"\right)"
        if x.op in INFIX and (rank[x.op] < rank[e.op] or
                       (rank[x.op] == rank[e.op] and (right or e.op == "^" or rank[e.op] <= 2))
                       or e.op == "∣" and rank[x.op] == 3):
            return r"\left(" + value + r"\right)"
        return value
    if e.op == "^":
        return side(a, False) + "^{" + math_expr(b) + "}"
    if e.op == "/":
        return r"\frac{" + math_expr(a) + "}{" + math_expr(b) + "}"
    sign = INFIX[e.op][1]
    if e.op == "*" and (b.op.isdecimal() or len(b.op) > 1 and not b.args):
        sign = r"\cdot"
    return side(a, False) + " " + sign + " " + side(b, True)


def tex(s, *, type_context=False):
    s = unparen(" ".join(s.split()))
    try:
        return _tex(s, type_context=type_context)
    except Unsupported as exc:
        escaped = s.translate(str.maketrans({"\\": r"\textbackslash{}", "_": r"\_", "{": r"\{",
            "}": r"\}", "%": r"\%", "$": r"\$", "#": r"\#", "&": r"\&", "^": r"\^{}"}))
        return notation_leak(r"\text{" + escaped + "}", f"unrendered formula {s!r} ({exc})")


def _tex(s, *, type_context):
    if (book := notation_book.get()) and (matched := book.projection_formulas.get(s)):
        return projection_reading(matched)
    if book:
        for carrier, role in book.function_families.items():
            if role.get("propertyType") == s:
                return r"\text{the stated property of }" + atom(carrier)
    notation = checked_notation.get()
    if notation:
        operators = notation.operators(s)
        if book:
            for op in operators:
                if not op.roles and not op.type_application and not op.alternatives:
                    book.operation_shapes.setdefault(op.declaration, op)
        if any(op.start == 0 and op.stop == len(s) for op in operators):
            return math_expr(arithmetic(s), type_context=type_context)
    if book and "[" in s:
        # Delaborators can expose instances on a predicate passed as a value.
        # Require a declared slot and an unambiguous local instance at each position.
        def resolve_instances(match):
            head, parameters = match.groups()
            _, entry = book.lookup(head)
            if entry and head not in book.locals:
                expected = [b["type"].split()[0] for b in entry["signature"]["binders"] if b["kind"] == "class"]
                selected = [book.local_classes.get(name.strip()) for name in parameters.split(",")]
                context = [typ for _, typ in {local for local in book.local_classes.values() if local is not None}]
                if (all(selected) and [typ.split()[0] for _, typ in selected] == expected
                        and all(context.count(typ) == 1 for _, typ in selected)):
                    return head
            return match[0]
        s = _INSTANCE_ARGUMENTS.sub(resolve_instances, s)
    if s.startswith("¬ "):
        return r"\neg\bigl(" + tex(s[2:]) + r"\bigr)"
    if match := re.fullmatch(r"∀ᶠ \((\S+) : (.+?)\) in (.+?), (.+)", s):
        name, typ, filter, predicate = match.groups()
        return (r"\bigl\{" + membership(tex(name), typ) + r"\mid " + tex(predicate)
                + r"\bigr\}\in " + tex(filter))
    quantifier, _, quantified = s.partition(" ")
    quantifiers = {"∃": (r"\exists", " s.t. "), "∀": (r"\forall", ", "), "Π": (r"\prod", ", ")}
    if quantifier in quantifiers:
        symbol, separator = quantifiers[quantifier]
        if parts := split_at(quantified, (separator,)):
            binder, _, body = parts
            if typed := split_at(unparen(binder), (" : ",)):
                name, _, ty = typed
                with scoped_notation(({"name": name, "type": ty},)):
                    bound = membership(tex(name), ty)
                    if quantifier == "Π":
                        return symbol + "_{" + bound + "} " + tex(body, type_context=True)
                    return symbol + " " + bound + r",\quad \bigl(" + tex(body) + r"\bigr)"
    operators = [] if "fun " in s or "match " in s else [(" <=> ", " => "), (" ∨ ", " ∧ "), (" → ",)]
    for ops in operators:
        parts = split_at(s, ops)
        if parts:
            left, op, right = parts
            def operand(v):
                inner = unparen(v)
                nested = (split_at(inner, (" <=> ", " => ", " ∨ ", " ∧ ", " → "))
                          or op == "→" and inner.startswith("Π "))
                layout = tex(inner, type_context=type_context or op == "→")
                return r"\bigl(" + layout + r"\bigr)" if nested else layout
            return operand(left) + " " + SIGNS[op] + " " + operand(right)
    # NeZero is a unary predicate. Leave other applications and infix contexts intact.
    head, _, arg = s.partition(" ")
    if head in PREDICATES and (re.fullmatch(r"\w+", arg) or unparen(arg) != arg):
        value = tex(arg)
        if unparen(arg) != arg:
            value = r"\left(" + value + r"\right)"
        op, operand = PREDICATES[head]
        return " ".join((value, op, operand))
    if s in SETS:
        return math_expr(Expr(s), type_context=type_context)
    return math_expr(arithmetic("(" + s + ")" if split_at(s, (",",)) else s), type_context=type_context)


def membership(names, ty):
    if _CARRIER.fullmatch(ty):
        return r"\text{set }" + names
    display = tex(ty, type_context=True)
    if display == r"\text{sets}":
        return r"\text{set }" + names
    typed = ty == "Prop" or any(arrow in ty for arrow in ("→", "↪", "Π"))
    return names + (r"\colon " if typed else r"\in ") + display


def projection_pattern(record):
    tags = record["operands"]
    surface = record["surface"]
    if not tags and surface.isdecimal():
        return [surface]
    if surface and tags and (book := notation_book.get()):
        head, *arguments = surface.split()
        projection = record["projection"]
        owners = (projection, projection.rsplit(".", 1)[0])
        docs = [span for owner in owners for span in re.findall(r"`([^`]+)`", book.declarations.get(owner, {}).get("doc") or "")]
        if (re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", head) and arguments == tags
                and any(words and words[0] == head for words in map(str.split, docs))):
            return head, tuple(tags)
    parts = re.split("(" + "|".join(map(re.escape, tags)) + ")", surface) if tags else [surface]
    tokens = [part.strip() for part in parts[::2]]
    if (sorted(parts[1::2]) != sorted(tags) or not any(tokens) or
            any(re.search(r"[A-Za-z0-9_.@]", token) or len(token) > 5 for token in tokens)):
        return None
    return parts


def projection_tex(pattern, operands):
    if isinstance(pattern, tuple):
        name, tags = pattern
        return r"\operatorname{" + name + r"}\left(" + ",".join(operands[tag] for tag in tags) + r"\right)"
    def token_tex(token):
        if token in INFIX:
            return " " + INFIX[token][1] + " "
        if token in SETS:
            return SETS[token]
        if token.isdecimal():
            return token
        if not token:
            return ""
        return r"\mathord{\text{" + token.translate(str.maketrans({
            "\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "%": r"\%",
            "&": r"\&", "#": r"\#", "^": r"\^{}", "~": r"\~{}",
        })) + "}}"
    return "".join(token_tex(part.strip()) if i % 2 == 0 else operands[part]
                   for i, part in enumerate(pattern)).strip()


def projection_reading(reading):
    pattern, operands = reading
    if pattern is None:
        return notation_leak(r"\text{unresolved operation}", "checked projection has no symbolic or documented named notation")
    rendered = {tag: tex(value) if re.fullmatch(r"\w+", value) else r"\left(" + tex(value) + r"\right)"
                for tag, value in operands.items()}
    return projection_tex(pattern, rendered)


def projection_clause(records):
    """Display checked symbolic notation for a data field, retaining its signature."""
    for record in records:
        surface = record["surface"]
        tags = record["operands"]
        if not tags and surface.isdecimal():
            return membership(surface, record["result"]) + r"\text{ is distinguished}"
        if not (pattern := projection_pattern(record)):
            continue
        variables = dict(zip(tags, ("u", "v")))
        notation = projection_tex(pattern, variables)
        if not tags:
            return membership(notation, record["result"]) + r"\text{ is distinguished}"
        domain = r",\quad ".join(membership(variables[tag], ty) for tag, ty in zip(tags, record["inputs"]))
        if record["relation"]:
            return r"\text{relation }" + notation + r",\quad " + domain
        return r"\text{operation }" + membership(notation, record["result"]) + r",\quad " + domain
    return None


def conditions(binders, *, individual=None):
    book = notation_book.get()
    binders = [{**b, "kind": "class"} if b.get("classParameter") else b for b in binders]
    documented = documented_structures(binders, book.structures) if book and book.structures else {}
    present = {b.get("id") for b in binders}
    families = {role["witness"]: (carrier, role) for carrier, role in book.function_families.items()
                if role["witness"] in present} if book else {}
    introduced = {role[key] for _, role in families.values() for key in ("carrier", "property") if key in role}
    binders = [binder for binder in binders if binder.get("id") not in introduced]
    projections = {b["id"]: clause for b in binders if b.get("projectionSymbols")
                   if (clause := projection_clause(b["projectionSymbols"])) is not None}
    groups = {}
    for binder in binders:
        if binder.get("id") in documented or binder.get("id") in projections:
            continue
        parts = binder["type"].split()
        if binder["kind"] == "class" and len(parts) == 2 and re.fullmatch(r"\w+", parts[1]):
            structure, carrier = parts
            groups.setdefault(carrier, set()).add(structure)
    replacements = {}
    for carrier, structures in groups.items():
        remaining = structures.copy()
        for bundle, noun in STRUCTURE_BUNDLES.items():
            if remaining.issuperset(bundle):
                replacements[carrier, bundle[0]] = has_structure(tex(carrier), noun)
                replacements.update(((carrier, part), "") for part in bundle[1:])
                remaining.difference_update(bundle)
        elements = [name for name in STRUCTURE_ELEMENTS if name in structures]
        if len(elements) > 1:
            values = ",".join(STRUCTURE_ELEMENTS[name] for name in elements)
            replacements[carrier, elements[0]] = values + r"\in " + tex(carrier) + r"\text{ are distinguished}"
            replacements.update(((carrier, name), "") for name in elements[1:])
    described = {carrier for carrier, assigned in groups.items()
                 if assigned.intersection(STRUCTURES.keys() | STRUCTURE_PROPERTIES.keys() | STRUCTURE_ELEMENTS.keys())}
    described.update(item[0] for item in documented.values() if item)
    out = []
    for (kind, ty), group in groupby(binders, lambda b: (b["kind"], b["type"])):
        ds = list(group)
        if len(ds) == 1 and (item := families.get(ds[0].get("id"))):
            carrier, role = item
            out.append(tex(carrier) + r"\text{ is a family of " + role["noun"] + r" from }"
                       + tex(role["domain"]) + r"\text{ to }" + tex(role["codomain"]))
            continue
        if kind == "class" and any(b.get("id") in documented or b.get("id") in projections
                                   or "structureLaw" in b for b in ds):
            for binder in ds:
                if item := documented.get(binder.get("id")):
                    carrier, wording = item
                    title, _, laws = wording.partition(" such that ")
                    clause = has_structure(tex(carrier), title)
                    if laws:
                        clause = (r"\begin{gathered}" + clause + r" \\ \text{such that " + laws + r"}\end{gathered}")
                    out.append(clause)
                elif binder.get("id") not in documented:
                    law = tex(binder["structureLaw"]) if "structureLaw" in binder else ""
                    clause = projections.get(binder.get("id"))
                    out.append(clause or (law if law and not _LEAK_MARK.search(law) else tex(ty, type_context=True)))
            continue
        if kind == "var" and not any(b["value"] for b in ds):
            names = [b["name"] for b in ds if not (ty.startswith("Type") and b["name"] in described)]
            if names:
                out.append(membership(",".join(tex(n) for n in names), ty))
                if individual is not None and len(names) > 1:
                    individual.update(membership(tex(n), ty) for n in names)
        elif kind == "class" and re.fullmatch(r"\w+(?: \w+)+", ty):
            cls, *args = ty.split()
            formatted = replacements.get((args[0], cls)) if len(args) == 1 else None
            if formatted is None:
                formatted = structure_clause(cls, list(map(tex, args))) or tex(ty, type_context=True)
            if formatted:
                out.append(formatted)
        else:
            for b in ds:
                out.append(tex(ty, type_context=kind == "class") if b["value"] is None
                           else tex(b["name"]) + ":=" + tex(b["value"]))
    return list(dict.fromkeys(out))


def relation(s):
    s = unparen(s)
    if split_at(s, (" ∧ ", " ∨ ", " => ", " <=> ")) or s.startswith(("∀", "∃", "Π", "¬")):
        return None
    return split_at(s, (" = ", " ≤ ", " < "))


def comparison_formula(s):
    return re.sub(r"¬\s*", "¬ ", unparen(s))


def bound_formula_key(expr, scope=()):
    op, args = expr.op, expr.args
    if op == "checked-binder":
        head, binder, *parts = args
        name, = binder.args
        if binder.op != "binder" or name.args:
            raise Unsupported("unrecognized checked binder")
        return (op, head.op, expr.frame, tuple(
            (part.op, bound_formula_key(part.args[0], (name.op, *scope) if part.op == "body" else scope))
            for part in parts))
    if op in {"∀", "∃", "Π", "Σ", "Σ'", "lambda", *BIG_OPERATORS}:
        *binders, body = args
        bounds = []
        for binder in binders:
            predicate = None
            if binder.op == "filtered-index":
                binder, predicate = binder.args
            if binder.args:
                if binder.op not in {"typed", "∈", "∉"}:
                    raise Unsupported("unrecognized binder")
                name, domain = binder.args
                bounds.append((binder.op, bound_formula_key(domain, scope)))
            else:
                name = binder
                bounds.append(None)
            if name.args:
                raise Unsupported("unrecognized binder name")
            scope = (name.op, *scope)
            if predicate is not None:
                bounds[-1] = ("filtered-index", bounds[-1], bound_formula_key(predicate, scope))
        return op, tuple(bounds), bound_formula_key(body, scope)
    if op in {"if-proof", "let", "match", "set", "×'"}:
        raise Unsupported("unhandled binding scope")
    children = tuple(bound_formula_key(arg, scope) for arg in args)
    if op in scope:
        return "bound", scope.index(op), children
    return op, children


def same_bound_formula(left, right):
    """Compare visible formulas up to renaming the binders handled here."""
    try:
        return bound_formula_key(arithmetic(left)) == bound_formula_key(arithmetic(right))
    except Unsupported:
        return False


def calc_lines(facts, conclusion, visible=None, inferences=None, book=None):
    """Join compatible equalities/order relations only inside one fixed scope."""
    edges, other, unique_relations = [], {}, set()
    if visible is None:
        visible = set()
    for formula, cite in facts.items():
        if formula == conclusion and len(facts) > 1 and not cite:
            continue
        rel = relation(formula)
        if not rel:
            other.setdefault(frozenset(cite), []).append(tex(formula))
            visible.add(formula)
        elif rel[0] == rel[2] and len(facts) == 1:
            other.setdefault(frozenset(cite), []).append(tex(formula))
            visible.add(formula)
        elif rel[0] != rel[2] and (rel, frozenset(cite)) not in unique_relations:
            unique_relations.add((rel, frozenset(cite)))
            edges.append((rel, cite, formula))
    lines = []
    while edges:
        ends = {r[2] for r, _, _ in edges}
        start = next((i for i,(r, _, _) in enumerate(edges) if r[0] not in ends), 0)
        (lhs, op, rhs), cite, formula = edges.pop(start)
        visible.add(formula)
        premises = [formula]
        parts = [(op, rhs, cite)]
        used = {lhs, rhs}
        while True:
            following = next((item for item in edges if item[0][0] == rhs and item[0][2] not in used), None)
            if following is None:
                break
            edges.remove(following)
            (_, op, rhs), cite, formula = following
            visible.add(formula)
            premises.append(formula)
            parts.append((op, rhs, cite))
            used.add(rhs)
        # The composed chain subsumes direct edges of the same or weaker strength.
        implied = set()
        points = [lhs] + [end for _, end, _ in parts]
        for i, start in enumerate(points[:-1]):
            ops = set()
            for op, end, _ in parts[i:]:
                ops.add(op)
                implied.add((start, "≤", end))
                if "<" in ops:
                    implied.add((start, "<", end))
                elif ops == {"="}:
                    implied.update([(start, "=", end), (end, "=", start)])
        edges = [(r, c, f) for r, c, f in edges if c or r not in implied]
        if inferences is not None and len(premises) > 1 and relation(conclusion) in implied:
            visible.add(conclusion)
            inferences.append(tuple(premises))
        multiline = len(parts) > 2 or (len(parts) > 1 and any(c for _, _, c in parts))
        steps = [SIGNS[op] + " " + tex(end) + references(c, book) for op,end,c in parts]
        line = (r"\begin{aligned}" + tex(lhs) + " &" + r" \\ &".join(steps) + r"\end{aligned}"
                if multiline else tex(lhs) + " " + " ".join(steps))
        lines.append(line)
    statements = []
    for cite, formulas in other.items():
        if cite and len(formulas) > 1:
            statements.append(r"\begin{gathered}" + r" \\ ".join(formulas) + r"\end{gathered}" + references(cite, book))
        else:
            statements.extend(f + references(cite, book) for f in formulas)
    return statements + lines


def reference_labels(nums, book=None, *, calculation=False):
    ordered = sorted(n for n in nums if isinstance(n, int))
    names = sorted(n for n in nums if isinstance(n, str))
    labels = [str(n) for n in ordered]
    for name in names:
        marker = None
        if book:
            marker = book.marker(name, calculation=True) if calculation else book.marker(name)
        labels.append(marker or notation_leak(r"\texttt{" + name.replace("_", r"\_") + "}",
                                              "missing mathematical reference: " + name))
    return labels


def compact_citations(labels):
    """Group consecutive library numbers only in an unordered citation set."""
    if len(labels) < 3 or not all(re.fullmatch(r"L[0-9]+", label) for label in labels):
        return ", ".join(f"[{label}]" for label in labels)
    numbers = sorted({int(label[1:]) for label in labels})
    runs = []
    for _, group in groupby(enumerate(numbers), lambda pair: pair[1] - pair[0]):
        items = [n for _, n in group]
        if len(items) >= 3:
            runs.append(f"[L{items[0]}]–[L{items[-1]}]")
        else:
            runs.extend(f"[L{n}]" for n in items)
    return ", ".join(runs)


def references(nums, book=None):
    labels = reference_labels(nums, book)
    return r"\qquad [" + ", ".join(labels) + "]" if labels else ""


def display(s):
    return "$$\n" + s + "\n$$"


def display_context(conditions):
    rows = []
    row = []
    for clause in conditions:
        if row and (len(row) == 3 or sum(map(len, row)) + len(clause) > 95):
            rows.append(r",\quad ".join(row))
            row = []
        row.append(clause)
    rows.append(r",\quad ".join(row))
    if len(rows) == 1:
        return display(rows[0])
    return display("\n".join([r"\begin{gathered}", (r", \\" + "\n").join(rows), r"\end{gathered}"]))


def stated(lead, formula):
    return [lead, display(formula)]


def conclude_elimination(result, premises):
    if premises:
        given = r",\quad ".join(map(tex, premises))
        return stated("Using the remaining premises gives", given + r"\quad\Longrightarrow\quad " + tex(result))
    return stated("This establishes", tex(result))


def graph_formula(surface, tree, path, record):
    try:
        term = tree.expression(path, checked_notation.get())
        if record.get("negation") and term.op == "=>":
            term = Expr("¬", (term.args[0],))
        rendered = math_expr(term)
    except Unsupported as exc:
        record.update(source="formula", reason=str(exc))
        return tex(surface)
    record["source"] = "dataGraph"
    return rendered


def reference_section(book, evidence=None, *, compact=False):
    if not book or not book.used:
        return []
    lines = []
    groups, sources = {}, {}
    indexed = ({book.used[n]: n for n in book.calculation_only - book.standalone if n in book.used}
               if compact else {})
    for marker, entry in book.entries():
        if marker in indexed and not entry.get("eliminationRule") and source_note(entry):
            location = entry["source"]
            sources.setdefault(location["module"], []).append((marker, location["line"]))
            if evidence is not None:
                evidence.setdefault("calculationReferences", {})[marker] = {
                    "declaration": indexed[marker], "source": location, "signature": entry["body"],
                    "binders": [{k: b[k] for k in ("name", "kind", "type")} for b in entry["binders"]]}
            continue
        label = " " + entry["label"] if entry["label"] else ""
        heading = f"**[{marker}]**{label}"
        if entry.get("eliminationRule"):
            heading = notation_leak(heading, "unrecovered elimination rule")
        if not compact:
            lines.append(heading)
        with scoped_notation(entry["binders"], fresh=True):
            symbols = notation_book.get()
            roots, tree = statement_roots(entry, entry["binders"], symbols.declarations if symbols else {},
                                          reference=True)

            def cited(binder=None):
                surface = binder["type"] if binder else entry["body"]
                key = binder.get("id") if binder else None
                record = {"reference": marker, "role": "hypothesis" if binder else "conclusion"}
                if evidence is not None:
                    evidence.setdefault("referenceExpressions", []).append(record)
                if key not in roots:
                    record.update(source="formula", reason="no matching reference expression root")
                    return tex(surface)
                record["occurrence"] = roots[key]
                return graph_formula(surface, tree, roots[key], record)

            premises = [cited(b) for b in entry["binders"] if b["kind"] == "hyp"]
            context = conditions([b for b in entry["binders"] if b["kind"] != "hyp"])
            if context and not compact:
                lines.append(display_context(context))
            result = cited()
        if premises:
            result = r",\quad ".join(premises) + r"\quad\Longrightarrow\quad " + result
        if compact:
            groups.setdefault(tuple(context or ()), []).append((heading, result, entry))
        else:
            lines.append(display(result))
            if note := source_note(entry):
                lines.append(note)
    for context, group in groups.items():
        if context and len(group) > 1:
            labels = [heading.split("[", 1)[1].split("]", 1)[0] for heading, _, _ in group]
            lines.append("Common assumptions for " + compact_citations(labels))
        if context:
            lines.append(display_context(context))
        for heading, result, entry in group:
            if source_note(entry):
                loc = entry["source"]
                heading += f" · `{loc['module']}`, line {loc['line']}"
            lines.extend([heading, display(result)])
    if compact and book.calculation_groups:
        lines.append("**Calculation details**")
        for labels, marker in book.calculation_groups.items():
            lines.append(f"**[{marker}]** " + compact_citations(labels))
    if sources:
        lines.append("**Calculation references by source line**")
        for module, citations in sources.items():
            lines.append(f"`{module}` · " + ", ".join(f"**[{label}]** {line}" for label, line in citations))
    return ["**Referenced results**", *lines] if lines else []


def notation_section(visible, *, given=(), references=None, placements=None):
    with scoped_notation(fresh=True):
        return _notation_section(visible, given, references, placements)


def observed_structure_operations(name, book):
    """Introduce visible type-changing operations supplied by this checked class."""
    def parameters(owner):
        signature = book.declarations.get(owner, {}).get("signature", {})
        return tuple(b["name"] for b in signature.get("binders", ())
                     if b["kind"] == "var" and b.get("explicit"))

    root = parameters(name)
    classes, pending = {}, [(name, root)]
    while pending:
        owner, arguments = pending.pop()
        seen = classes.setdefault(owner, set())
        if arguments in seen:
            continue
        seen.add(arguments)
        bindings = dict(zip(parameters(owner), arguments))
        for field in book.declarations.get(owner, {}).get("fields", ()):
            if field["kind"] == "class":
                head, *args = field["type"].split()
                if len(args) == len(parameters(head)) and args and all(arg in bindings for arg in args):
                    pending.append((head, tuple(bindings[arg] for arg in args)))

    lines = []
    for declaration, operator in tuple(book.operation_shapes.items()):
        if declaration not in book.declarations:
            continue
        signature = book.declarations[declaration]["signature"]
        binders = signature["binders"]
        requirements = set()
        for binder in binders:
            if binder["kind"] == "class" or binder.get("classParameter"):
                head, *args = binder["type"].split()
                requirements.update(tuple(zip(args, values)) for values in classes.get(head, ())
                                    if len(args) == len(values))
        if len(requirements) != 1:
            continue
        indices = dict(requirements.pop())
        domains = [b["type"] for b in binders if b["kind"] == "var" and b.get("explicit")]
        codomain = signature["body"]
        if not (1 <= len(domains) <= 2 and len(domains) == len(operator.operands)
                and any(domain != codomain for domain in domains)
                and all(re.fullmatch(IDENTIFIER, ty) for ty in (*domains, codomain))):
            continue
        domains = [indices.get(t, t) for t in domains]
        codomain = indices.get(codomain, codomain)
        carriers = {b["name"] for b in binders if _CARRIER.fullmatch(b["type"])}
        if any(t in carriers and t not in root for t in (*domains, codomain)):
            continue
        variables = [Expr(v) for v in ("x", "y")[:len(domains)]]
        operands = dict(zip(operator.operands, variables))
        formula = _checked_expression(operator, lambda start, stop: operands[start, stop])
        with scoped_notation(binders):
            operation = math_expr(formula)
            domain = r"\times ".join(tex(t, type_context=True) for t in domains)
            result = tex(codomain, type_context=True)
        if any(_LEAK_MARK.search(s) for s in (operation, domain, result)):
            continue
        arguments = "x" if len(variables) == 1 else "(x,y)"
        lines.append(display(domain + r"\longrightarrow " + result + r",\qquad " + arguments
                             + r"\longmapsto " + operation))
    return root, list(dict.fromkeys(lines))


def _definition_bodies(equation, book):
    """Use checked field equalities only as a complete group in their own scope."""
    if record := equation.get("structure"):
        data = record.get("dataFields", [])
        proofs = record.get("proofObligations", [])
        fields = data + proofs
        bound = {b["id"] for b in equation["binders"]}
        if (not data or not proofs or len(fields) != record.get("fieldCount")
                or {f.get("position") for f in fields} != set(range(len(fields)))
                or any(f.get("defeq") is not True or not bound.issuperset(f["freeBindings"]) for f in fields)
                or any(not f.get("proposition") for f in proofs)
                or any(book.declarations.get(f["projection"], {}).get("projection") != f["position"] + 1
                       for f in data)):
            return ()
        bodies = [f["body"] for f in data]
    else:
        bodies = [equation["body"]]

    # The dependency inventory includes the entire instance search path.
    # Reject a receiverless projection only if the printed expression actually
    # exposes it. Checked operator syntax already accounts for implicit inputs.
    hidden = {name for name in equation.get("dependencies", ())
              if (entry := book.declarations.get(name)) and entry.get("projection") is not None
              and not any(b.get("explicit") for b in entry["signature"]["binders"])}
    if hidden:
        for body in bodies:
            try:
                pending = [arithmetic(body)]
            except Unsupported:
                return ()
            while pending:
                expr = pending.pop()
                if not expr.args and expr.op not in book.locals and book.lookup(expr.op)[0] in hidden:
                    return ()
                pending.extend(expr.args)
    return bodies


def _local_reading(rows):
    """Keep a short explanation together, using display math in every viewer."""
    if any("\n" in row or len(row) > 240 for row in rows):
        return None
    if len(rows) == 1:
        return display(rows[0])
    return display("\n".join([r"\begin{gathered}", (r" \\" + "\n").join(rows), r"\end{gathered}"]))


def _notation_section(visible, given, references, placements):
    book = notation_book.get()
    if not book or not (book.used or book.named_structures):
        return []
    lines = []
    groups = []
    compact = book.published is not None
    # Keep the complete reading as the deduplication key. Only shorten the
    # printed copy, since another theorem may bind the same letters differently.
    shortened = {}
    readings = {}

    def add_context(context, *, parameters=None):
        if not context:
            return []
        index = 0
        if compact and not in_references:
            # Stop at the first new binding. Subsequent clauses may depend on it.
            while index < len(context) and context[index] in given and not _LEAK_MARK.search(context[index]):
                if parameters is not None and (index >= len(parameters) or parameters[index] != context[index]):
                    break
                index += 1
            if index:
                shortened[len(lines)] = display_context(context[index:]) if index < len(context) else ""
        lines.append(display_context(context))
        return context[index:]

    def simple_reading(formula, remaining, *, equation=False):
        # A signature says what type an object has. It does not define its value.
        if placements is None or not named or label or operations or len(remaining) > 1:
            return
        if remaining:
            rows = [r"\text{Here }" + formula + ",", r"\text{where }" + remaining[0]]
        else:
            rows = [(r"\text{where }" if equation else r"\text{Here }") + formula]
        readings[next_name] = _local_reading(rows)

    described = set()
    described_operations = set()
    described_projections = set()
    sources = "\n".join(visible)
    appendix = "\n".join(references or ())
    direct = {name for name, marker in book.used.items() if marker in sources or marker in appendix}
    in_references = False
    while True:
        next_name = next((name for name, marker in book.used.items()
                          if name not in described and marker in sources), None)
        if not next_name:
            if in_references or not appendix:
                break
            # Exhaust the definitions needed by the proof before considering
            # symbols introduced only by the general statements of its lemmas.
            sources = appendix
            in_references = True
            continue
        described.add(next_name)
        if next_name in described_projections:
            continue
        first = len(lines)
        groups.append((next_name, first, in_references))
        marker = book.used[next_name]
        entry = book.declarations[next_name]
        definition = book.definition_link(next_name, entry)
        label = short_doc(entry["doc"])
        if not label and next_name not in book.documented_roles:
            label = documented_type_name(entry["doc"], next_name)
        parameters, uses = observed_structure_operations(next_name, book) if entry["class"] else ((), [])
        operations = [line for line in uses if line not in described_operations]
        if operations and parameters:
            marker += r"\left(" + ",".join(map(tex, parameters)) + r"\right)"
        lines.append(display(marker))
        if label:
            lines.append(label + ".")
        if operations:
            lines.extend(["Operation signatures used here.", *operations])
            described_operations.update(operations)
        named = next_name in book.source_names or next_name in book.documented_roles
        provenance = len(lines)
        if definition:
            lines.append(f"[Library definition]({definition})")
            if compact and (next_name in book.descriptive or next_name in book.symbols) and not operations:
                # A descriptive operator already carries the role. Preserve
                # its source without expanding implementation dependencies.
                continue
            # Library structures and the symbols introduced only to read a
            # definition are explained at the cited declaration.
            if entry["class"] or next_name not in direct:
                continue
        elif note := source_note(entry):
            lines.append(note)
        if compact and named and len(lines) > provenance:
            shortened[provenance] = ""
        equation = entry["equation"] if entry["projection"] is None else None
        if equation:
            with scoped_notation(equation["binders"]):
                context = conditions(equation["binders"])
                formulas = [tex(body) for body in _definition_bodies(equation, book)]
            if formulas and not any(_LEAK_MARK.search(line) for line in (*context, *formulas)):
                introduced = all(marker in formula for formula in formulas)
                if compact and named and not operations and introduced:
                    shortened[first] = ""
                remaining = add_context(context)
                if introduced and len(formulas) == 1:
                    simple_reading(formulas[0], remaining, equation=True)
                lines.extend(map(display, formulas))
                sources += "\n" + "\n".join(lines[first:])
                continue
        if next_name in book.checked_operations and not (definition or label or source_note(entry)):
            lines.append(notation_leak("A readable definition is missing.",
                                       f"missing readable definition for checked declaration {next_name}"))
        if entry["laws"] or entry.get("fields"):
            fields = entry.get("fields", [])
            if entry["laws"]:
                fields = [field for field in fields if field["kind"] != "class"]
            with scoped_notation(entry["signature"]["binders"]):
                for i, field in enumerate(fields, 1):
                    spelling = source_words(field["name"]) if next_name in book.source_names else None
                    book.locals[field["name"]] = (named_type_application(spelling, ()) if spelling
                                                  else "d_{" + str(i) + "}")
                    projection = field.get("projectionName")
                    if spelling and book.source_names.get(projection) == spelling:
                        described_projections.add(projection)
                context = conditions(entry["signature"]["binders"] + fields)
                # A field is part of the definition even if a theorem variable
                # happens to share its name and type.
                parameters = conditions(entry["signature"]["binders"]) if compact and fields else None
                remaining = add_context(context, parameters=parameters)
                laws = [tex(law) for law in entry["laws"]]
                lines.extend(map(display, laws))
                # Only introduce a short record when every parameter is
                # already in scope and its single data field is still visible.
                if (placements is not None and named and not (operations or label or entry["class"])
                        and entry["signature"].get("typeResult") and len(fields) == len(remaining) == 1
                        and fields[0]["kind"] == "var" and len(laws) <= 2
                        and context == parameters + remaining):
                    args = [tex(b["name"]) for b in entry["signature"]["binders"]
                            if b["kind"] == "var" and b.get("explicit", True)]
                    owner = marker + (r"\left(" + ",".join(args) + r"\right)" if args else "")
                    rows = [r"\text{An element of }" + owner + r"\text{ has }" + remaining[0]]
                    if laws:
                        rows.append(r"\text{with }" + r",\qquad ".join(laws))
                    readings[next_name] = _local_reading(rows)
        else:
            signature = entry["signature"]
            with scoped_notation(signature["binders"]):
                context = conditions(signature["binders"])
                values = [tex(b["name"]) for b in signature["binders"]
                          if b["kind"] == "var" and b.get("explicit", True)]
                output = tex(signature["body"], type_context=True)
            if definition and any(_LEAK_MARK.search(line) for line in (*context, output)):
                shortened.pop(provenance, None)
                if context:
                    lines.append(display_context(context))
                continue
            if compact and named and not operations:
                shortened[first] = ""
            remaining = add_context(context)
            application = marker + (r"\left(" + ",".join(values) + r"\right)" if values else "")
            formula = application + r"\colon " + output
            simple_reading(formula, remaining)
            lines.append(display(formula))
        sources += "\n" + "\n".join(lines[first:])
    if compact:
        # Named structures are already introduced by their mathematical role.
        # Full mode also lists each declaration link separately.
        body, notes = [], []
        uses = [*visible, *(references or ())] if placements is not None else []
        ends = [start for _, start, _ in groups[1:]] + [len(lines)]
        for (name, start, reference_only), end in zip(groups, ends):
            paragraphs = tuple(lines[start:end])
            destination = notes if reference_only else body
            if any(re.search(r"\\(?:mathcal C|mathsf f)_\{\d+\}", line) or _LEAK_MARK.search(line)
                   for line in paragraphs):
                # Anonymous symbols have article-local numbering. Preserve
                # their definitions and all strict diagnostics verbatim.
                destination.extend(paragraphs)
                continue
            key = name, paragraphs
            if key not in book.published:
                reading = readings.get(name)
                anchor = next((i for i, part in enumerate(uses) if book.used[name] in part), None) if reading else None
                if anchor is not None:
                    placements.setdefault(anchor, []).append(reading)
                else:
                    destination.extend(part for i in range(start, end) if (part := shortened.get(i, lines[i])))
                book.published.add(key)
        if notes:
            references.extend(["**Notation**", *notes])
        return ["**Notation**", *body] if body else []
    for name, label in book.named_structures.items():
        entry = book.declarations[name]
        label = re.sub(r"([\[\]_*\x60])", r"\\\1", label)
        if definition := book.definition_link(name, entry):
            lines.append(f"[Lean declaration for {label}]({definition})")
        elif note := source_note(entry):
            lines.append(f"{label}. {note}")
    return ["**Notation**", *lines] if lines else []


def local_function_names(result, instantiation):
    """Name repeated checked function arguments in one deduction's formula."""
    values = {value for role, value in instantiation
              if role == "value" and unparen(value).startswith("fun ")}
    if not values:
        return (), {}
    try:
        formula = arithmetic(result)
        candidates = {arithmetic(value) for value in values}
    except Unsupported:
        return (), {}
    occurrences = Counter()

    def count(e):
        if e in candidates:
            occurrences[e] += 1
        elif e.op in {"=", "checked-operator", "@"}:
            for arg in e.args:
                count(arg)

    count(formula)
    names = set(re.findall(IDENTIFIER, result))
    if notation := notation_book.get():
        names.update(notation.locals)
    aliases = {}
    definitions = []
    for e in occurrences:
        if occurrences[e] < 2:
            continue
        base = "u" if len(aliases) % 2 == 0 else "v"
        name, suffix = base, 0
        while name in names:
            suffix += 1
            name = f"{base}_{suffix}"
        names.add(name)
        aliases[e] = Expr(name)
        definitions.append(tex(name) + r" \coloneqq " + math_expr(e))
    return definitions, aliases


def tex_with_names(formula, aliases):
    def replace(e):
        if e in aliases:
            return aliases[e]
        if e.op == "lambda":
            shape = bound_formula_key(e)
            for candidate, alias in aliases.items():
                if bound_formula_key(candidate) == shape:
                    return alias
        if e.op in {"=", "checked-operator", "@"}:
            return Expr(e.op, tuple(replace(arg) for arg in e.args), e.frame)
        return e

    if aliases:
        try:
            return math_expr(replace(arithmetic(formula)))
        except Unsupported:
            pass
    return tex(formula)


def render_graph_proof(steps, numbers, book, *, owners=None, conversions=None, merges=None, binders=(),
                       specializations=None, rewrite_chains=None, evidence_steps=None, theorem_number=None,
                       expression_source=None, expression_log=None, shared=None, move_before=None):
    lines = []
    case_counts = {}
    conversions = conversions or {}
    summaries, subproof_conversions, folded, pointwise = merges or ({}, {}, set(), {})
    named_arguments = {}
    specializations = specializations or {}
    rewrite_chains = rewrite_chains or {}
    assumptions = {f"root/a{i}": binder for i, binder in enumerate(
        (b for b in binders if b["kind"] in {"class", "hyp"}), 1)}
    displayed = {}
    representatives, shared_sources, absorbed = shared or ({}, {}, set())
    grouped = {}

    by_id = {s["id"]: s for s in (evidence_steps or {}).values()}

    renamed = {}

    def checked_term(key, formula, source=None):
        entry = evidence_steps[key]
        tree, path, _, _ = expression_source.resolve(source or entry["id"], formula, by_id, entry)
        return tree.expression(path, checked_notation.get())

    def same_checked_binders(key, actual, expected):
        entry = evidence_steps[key]
        if len(entry["premises"]) != 1 or entry["premises"][0]["formula"] != actual:
            return False
        parent = entry["premises"][0]["establishedBy"]
        if parent not in displayed or not entry["graphOccurrences"]:
            return False
        origin = entry["graphOccurrences"][0]
        if expression_source.expected.get(origin, (None,))[0] != expected:
            return False
        try:
            left = checked_term(key, actual, parent)
            right = checked_term(key, expected)
            if bound_formula_key(left) != bound_formula_key(right):
                return False
        except Unsupported:
            return False
        renamed[entry["id"]] = parent
        entry["renamingOf"] = parent
        return True

    def proof_tex(key, formula, source=None, *, premise=False, goal_binders=()):
        if expression_source is None:
            return tex(formula)
        step = evidence_steps[key]["id"]
        if not premise:
            source = step
        record = {"step": step, "role": "premise" if premise else "conclusion", "from": source}
        if not premise and evidence_steps[key].get("refutation"):
            record["negation"] = True
        expression_log.append(record)
        try:
            tree, path, origin, index = expression_source.resolve(source, formula, by_id, evidence_steps[key])
        except Unsupported as exc:
            record.update(source="formula", reason=str(exc))
            return tex(formula)
        record["occurrence"] = origin or path
        if index is not None:
            record["expression"] = index
            if path != "display/result":
                record["subexpression"] = path
        if goal_binders:
            try:
                statement = local_goal(tree.expression(path, checked_notation.get()), goal_binders)
            except Unsupported:
                statement = None
            if statement:
                record.update(source="dataGraph", role="goal")
                return statement
        return graph_formula(formula, tree, path, record)

    def premise_terms(key, formulas, recent=(), *, plain=None, numbered=False):
        """Cite only prior visible conclusions with the checked premise's exact source."""
        if not evidence_steps:
            return list(map(tex, formulas))
        entry = evidence_steps[key]
        sources = {}
        for premise in entry.get("calculation", {}).get("inputs", entry["premises"]):
            sources.setdefault(premise["formula"], set()).add(premise["establishedBy"])
        resolved = []
        for formula in formulas:
            candidates = sources.get(formula, ())
            source = next(iter(candidates)) if len(candidates) == 1 else None
            source = renamed.get(source, source)
            source = shared_sources.get(source, source)
            source = grouped.get(source, source)
            resolved.append(source if source in displayed else None)
        # A reference-only antecedent must cover the entire immediately preceding
        # run of required facts. No lookback across an intervening block.
        # Shared facts have their own numbered block. They do not
        # interrupt the immediately preceding chain of local deductions.
        local_run = [sid for sid in resolved if sid not in shared_sources]
        short = (merges is not None and bool(local_run) and all(local_run)
                 and len(set(local_run)) == len(local_run)
                 and set(local_run) == set(recent[-len(local_run):]))
        values = []
        used_groups = set()
        for formula, source in zip(formulas, resolved):
            if source in grouped:
                if source in used_groups:
                    continue
                used_groups.add(source)
            if source is None:
                candidates = sources.get(formula, ())
                fact = next(iter(candidates)) if len(candidates) == 1 else None
                values.append(proof_tex(key, formula, fact, premise=True))
                continue
            marker = r"\text{[" + "\ue002" + source + "\ue003" + "]}"
            cite_only = short or numbered or source in shared_sources or "goalLabel" in by_id[source]
            # A citation may point through a checked renaming. Render the
            # premise from the original edge, which has its own binder names.
            original, = sources[formula]
            value = "" if cite_only else proof_tex(key, formula, original, premise=True)
            if plain is not None:
                plain.append(value)
            values.append(marker if cite_only else marker + r"\; " + value)
            entry.setdefault("factReferences", []).append({
                "establishedBy": source, "restated": not cite_only})
        return values

    # Claims are numbered in manuscript order but become available only
    # when the checked block (or its unique closing consumer) has finished.
    goal_stack = []
    goal_counts = Counter()

    def local_goal(term, binders):
        variables, assumptions = [], []
        with scoped_notation(binders):
            for binder in binders:
                if binder["kind"] == "hyp":
                    assumptions.append(math_expr(term.args[0]))
                    term = term.args[1]
                else:
                    _, name, typ, body = term.args
                    domain, = typ.args
                    variables.append(binder_domain(atom(name.args[0].op, bound=True), domain,
                                                   math_expr(domain, type_context=True)))
                    term = body.args[0]
            rows = []
            if variables:
                rows.append(r"\text{Fix }" + r",\quad ".join(variables))
            if assumptions:
                rows.append(r"\text{Assume }" + r",\quad ".join(assumptions))
            rows.append(r"\text{Show }\;" + math_expr(term))
            return r"\begin{gathered}" + r" \\ ".join(rows) + r"\end{gathered}"

    def open_goal(key, result, binders, closing):
        owner = evidence_steps[key]
        target, formula = key, result
        if closing and not closing[2]:
            target, formula, _ = closing
        entry = evidence_steps[target]
        prefix = goal_stack[-1] if goal_stack else (f"G{theorem_number}" if theorem_number is not None else "G")
        goal_counts[prefix] += 1
        label = f"{prefix}.{goal_counts[prefix]}"
        owner["goalBlock"] = {"label": label, "parent": goal_stack[-1] if goal_stack else None,
                              "scope": owner["branches"][0], "establishedBy": entry["id"]}
        entry["goalLabel"] = label
        goal_stack.append(label)
        # Only omit introductions when the printed telescope explicitly
        # binds the same variables in order, including all hypotheses.
        introduced = False
        try:
            term = checked_term(target, formula)
            seen_hypothesis = False
            for b in binders:
                if b.get("value") is not None or (seen_hypothesis and b["kind"] != "hyp"):
                    break
                if b["kind"] == "hyp" and term.op == "=>":
                    seen_hypothesis = True
                    term = term.args[1]
                elif (term.op == "checked-binder" and len(term.args) == 4 and term.args[0].op == "∀"
                      and term.args[1].args[0].op == b["name"]):
                    term = term.args[-1].args[0]
                else:
                    break
            else:
                introduced = True
        except Unsupported:
            pass
        formatted = binders if introduced and not owner.get("refutation") else ()
        lines.extend(stated(f"**Claim [{label}]**", proof_tex(target, formula, goal_binders=formatted)))
        return label, target, introduced

    def direct_application(deductions, final):
        visible = [d for d in deductions if evidence_steps[id(d)]["id"] not in absorbed]
        if len(visible) != 1:
            return None
        item, = visible
        step = item[3] if item[0] == "uses_data" else item
        entry = evidence_steps[id(item)]
        if (step[0] != "application" or step[1] != final or id(item) in specializations
                or id(item) in folded or id(item) in summaries or entry.get("calculation")
                or any(grouped.get(sid, sid) not in displayed for sid in
                       (shared_sources.get(p["establishedBy"]) for p in entry["premises"]))):
            return None
        return id(item)

    def walk(items, case_path=(), *, local=False, moving=False, cases_goal=None, direct=None):
        recent_deductions = []
        last_structures = ()
        next_in_structure_group = -1
        for index, item in enumerate(items):
            key = id(item)
            if move_before and not moving:
                entry = evidence_steps[key]
                if entry.get("displayBefore") or (entry.get("sharedFact") and entry["id"] not in absorbed):
                    continue
                if entry["id"] in move_before:
                    walk(move_before[entry["id"]], case_path, local=local, moving=True)
                    recent_deductions.clear()
            if evidence_steps and evidence_steps[key].get("combinedInto"):
                continue
            if absorbed and evidence_steps[key]["id"] in absorbed:
                continue
            if key in folded or key in conversions and conversions[key] is None:
                continue
            step = item[3] if item[0] == "uses_data" else item
            data_premises = tuple(dict.fromkeys(formula for formula, _, _ in item[2])) if step is not item else ()
            first_paragraph = len(lines)
            visible_deduction = False
            if (data_premises and step[0] not in {"application", "infer"}
                    and not (shared and step[0] == "witness")):
                lines.extend(stated("Use the established conditions", r",\quad ".join(map(tex, data_premises))))
            chain = evidence_steps[key].get("relationChain") if evidence_steps else None
            plan = evidence_steps[key].get("calculation") if evidence_steps else None
            contradiction = evidence_steps[key].get("contradiction") if evidence_steps else None
            if not contradiction and evidence_steps and evidence_steps[key].get("leadsToContradiction"):
                lines.append("The assumption now leads to a contradiction.")
            if key == direct:
                entry = evidence_steps[key]
                labels = reference_labels({numbers.get(step[2], step[2])}, book)
                citations = [f"[{label}]" for label in labels]
                seen_facts = set()
                for premise in entry["premises"]:
                    source = shared_sources.get(premise["establishedBy"])
                    if not source:
                        continue
                    source = grouped.get(source, source)
                    if source not in seen_facts:
                        seen_facts.add(source)
                        citations.append("[\ue002" + source + "\ue003]")
                        entry.setdefault("factReferences", []).append({"establishedBy": source, "restated": False})
                cited = " and ".join(citations)
                lines.append(f"By {cited}, this proves [{goal_stack[-1]}].")
                visible_deduction = True
            elif contradiction:
                inputs = list(dict.fromkeys(p["formula"] for p in evidence_steps[key]["premises"]))
                given = premise_terms(key, inputs, recent_deductions)
                rules = reference_labels(set(contradiction["rules"]), book, calculation=True)
                reason = compact_citations(reference_labels([contradiction["rule"]], book))
                lead = "Under this assumption, the calculation"
                if rules:
                    label = book.calculation_groups.setdefault(tuple(rules),
                        f"C{theorem_number}.{len(book.calculation_groups) + 1}")
                    contradiction["reference"] = label
                    lead += f" in [{label}]"
                lines.extend(stated(lead + " would give the following contradiction",
                                    r",\quad ".join(given) + r"\quad\Longrightarrow\quad "
                                    + proof_tex(key, step[1]) + r"\qquad\text{(impossible by " + reason + ")}"))
            elif plan and plan["kind"] == "witness":
                labels = reference_labels(plan["rules"], book)
                inputs = premise_terms(key, [p["formula"] for p in plan["inputs"]], numbered=True)
                lines.extend(stated("Take as witness", membership(tex(step[2]), step[3])))
                cited = " by " + compact_citations(labels) if labels else ""
                lines.extend(stated("The required properties follow" + cited + " from", r",\quad ".join(inputs)))
            elif plan:
                labels = reference_labels(plan["rules"], book, calculation=plan["indexRules"])
                reason = ("Combining these facts" if plan["kind"] == "conjunction" else "Calculating")
                if labels:
                    reason += " using " + compact_citations(labels)
                inputs = premise_terms(key, [p["formula"] for p in plan["inputs"]], recent_deductions,
                                       numbered=plan["kind"] == "conjunction")
                conclusion = proof_tex(key, step[1])
                if inputs:
                    if len(conclusion) + sum(map(len, inputs)) > 185:
                        conclusion = (r"\begin{gathered}" + r", \\ ".join(inputs)
                                      + r" \\ \Longrightarrow\quad " + conclusion + r"\end{gathered}")
                    else:
                        conclusion = r",\quad ".join(inputs) + r"\quad\Longrightarrow\quad " + conclusion
                lines.extend(stated(reason + ", we obtain", conclusion))
                visible_deduction = True
            elif chain:
                parts = [tex(chain["sides"][0])]
                for sign, side, rule in zip(chain["relations"], chain["sides"][1:], chain["rules"]):
                    citation = references({numbers.get(rule, rule)}, book)
                    parts.append("&" + INFIX[sign][1] + " " + tex(side) + citation)
                if chain["premises"]:
                    lines.extend(stated("Using", r",\quad ".join(map(tex, chain["premises"]))))
                lines.append(display(r"\begin{aligned}" + parts[0] + " " + r" \\ ".join(parts[1:]) + r"\end{aligned}"))
                visible_deduction = True
            elif step[0] == "define":
                _, name, value = step
                lines.append(display(tex(name) + " := " + tex(value)))
            elif step[0] == "property":
                _, result, owner = step
                lines.append(display(proof_tex(key, result) + r"\quad\text{(By the defining property of }"
                                     + tex(owner) + r"\text{)}"))
                visible_deduction = True
            elif step[0] == "stated_law":
                _, result, structures, inputs = step
                next_item = items[index + 1] if index + 1 < len(items) else ()
                same_next = next_item[:1] == ("stated_law",) and next_item[2] == structures
                if index == next_in_structure_group:
                    premises = []
                elif structures == last_structures:
                    lines.append("By the same structural assumptions," if len(structures) > 1
                                 else "By the same structural assumption,")
                    premises = []
                else:
                    premises = []
                    notation = notation_book.get()
                    for formula, reference, _ in structures:
                        binder = assumptions.get(reference)
                        named = binder and notation and any(role.get("property") == binder["id"]
                                                            for role in notation.function_families.values())
                        clauses = conditions([binder]) if binder and not named else ()
                        premises.extend(clauses or (tex(formula, type_context=True),))
                    last_structures = structures
                    if same_next:
                        lines.extend(stated("The following deductions use", r",\quad ".join(premises) + "."))
                        premises = []
                if same_next:
                    next_in_structure_group = index + 1
                premises.extend(map(tex, inputs))
                antecedent = r",\quad ".join(premises) + r"\quad\Longrightarrow\quad " if premises else ""
                lines.append(display(antecedent + proof_tex(key, result)))
            elif step[0] in {"data_subproof", "subproof"}:
                recent_deductions.clear()
                _, result, binders, final, deductions = step
                for_data = step[0] == "data_subproof"
                refutation = evidence_steps and evidence_steps[key].get("refutation")
                closing = subproof_conversions.get(key)
                goal = None
                introduced = False
                if shared:
                    goal, target, introduced = open_goal(key, result, binders, closing)
                    if refutation:
                        lines.append("**Proof by contradiction.**")
                elif for_data:
                    lines.extend(stated("First we show that", proof_tex(key, result)))
                else:
                    lines.append("**Proof by contradiction.**" if refutation else "**Subproof.**")
                with scoped_notation(binders):
                    groups = [(kind, list(items)) for kind, items in groupby(binders, key=lambda b: b["kind"])]
                    if (for_data and not introduced and [kind for kind, _ in groups] == ["var", "hyp"]
                            and all(b.get("value") is None for b in binders)):
                        _, variables = groups[0]
                        _, hypotheses = groups[1]
                        fixed = r",\quad ".join(conditions(variables))
                        given = r",\quad ".join(tex(h["type"]) for h in hypotheses)
                        lines.extend(stated("For this, fix", fixed + r"\quad\text{with}\quad " + given + "."))
                    elif not introduced or refutation:
                        for binder in binders:
                            if for_data and binder.get("value") is not None:
                                if binder["kind"] != "hyp":
                                    lines.extend(stated("Set", tex(binder["name"]) + " := " + tex(binder["value"])))
                            elif binder["kind"] == "hyp":
                                lines.extend(stated("Assume", tex(binder["type"])))
                            else:
                                lines.extend(stated("Fix", membership(tex(binder["name"]), binder["type"])))
                    last_cases = (goal and deductions and deductions[-1][0] == "cases"
                                  and deductions[-1][1] == final)
                    direct_step = (direct_application(deductions, final)
                                   if goal and introduced and not closing and not refutation and not for_data else None)
                    walk(deductions, case_path, local=True, cases_goal=id(deductions[-1]) if last_cases else None,
                         direct=direct_step)
                    if not deductions and not goal:
                        lines.extend(stated("The conclusion is the hypothesis", tex(final)))
                    if closing and closing[2]:
                        conversion, _, witness, child, reflexive = closing
                        first = len(lines)
                        aliases = named_arguments.get(child, {})
                        left, right = [[tex_with_names(value, aliases) for value in witness[side]]
                                       for side in ("left", "right")]
                        equations = [left[0] + " = " + right[0]] if reflexive else [
                            expected + " = " + actual for expected, actual in (left, right) if expected != actual]
                        if equations:
                            lines.extend(stated("By definition, we have", r",\quad ".join(equations)))
                        if not reflexive and equations:
                            lines.append("Together with the preceding equality, these identities give equality at the fixed arguments.")
                        if owners is not None:
                            owners.update((i, conversion) for i in range(first, len(lines)))
                if goal:
                    goal_stack.pop()
                    lead = ("The cases together prove" if last_cases else
                            "This contradiction proves" if refutation else
                            "The hypothesis gives" if not deductions else
                            "By definition, this proves" if closing else "This proves")
                    if not direct_step:
                        lines.append(f"{lead} [{goal}].")
                    finished = evidence_steps[target]
                    displayed[finished["id"]] = len(lines) - 1, finished
                    if owners is not None and not direct_step:
                        owners[len(lines) - 1] = target
                elif not for_data:
                    if closing and not closing[2]:
                        conversion, conclusion, *_ = closing
                        first = len(lines)
                        lead = "The contradiction proves the following negation" if refutation else "By definition, this establishes"
                        lines.extend(stated(lead, tex(conclusion)))
                        if evidence_steps:
                            converted = evidence_steps[conversion]
                            displayed[converted["id"]] = len(lines) - 1, converted
                        if owners is not None:
                            owners.update((i, conversion) for i in range(first, len(lines)))
                    elif not closing:
                        if refutation:
                            lines.extend(stated("This rules out the assumption. Thus", proof_tex(key, result)))
                        else:
                            lines.extend(stated("This establishes", proof_tex(key, result)))
                        visible_deduction = True
            elif step[0] == "equivalence":
                _, _, _, directions = step
                for index, direction in enumerate(directions, 1):
                    lines.append(f"**Direction {index}.**")
                    if direction.steps:
                        walk(direction.steps, case_path)
                    else:
                        lines.extend(stated("Use the hypothesis", tex(direction.conclusion)))
                lines.append("The two directions establish the equivalence.")
            elif step[0] == "conjuncts":
                _, premise, parts = step
                lines.extend(stated("Take the two conjuncts", tex(premise) + r"\quad\Longrightarrow\quad "
                                    + r",\quad ".join(map(tex, parts))))
            elif step[0] == "natural":
                _, result, rule, index, blocks, premises, start = step
                if rule == "induction":
                    lines.extend(stated("We use induction on", tex(index)))
                    headings = (None, None)
                    if start is not None:
                        headings = (tex(index) + " = " + tex(start), None)
                else:
                    lines.append("We distinguish the following cases.")
                    headings = (tex(f"{index} = 0"), tex(f"{index} ≠ 0"))
                for which, (guard, block) in enumerate(zip(headings, blocks)):
                    number = case_counts.get(case_path, 0) + 1
                    case_counts[case_path] = number
                    nested_path = (*case_path, number)
                    if rule == "cases":
                        label = ".".join(map(str, nested_path))
                        lines.append(f"**Case {label}.**")
                    else:
                        lines.append(("**Base case.**", "**Induction step.**")[which])
                    if guard:
                        lines.append(display(guard))
                    if block.steps:
                        walk(block.steps, nested_path)
                    else:
                        lines.extend(stated("The conclusion is the hypothesis", tex(block.conclusion)))
                lines.extend(conclude_elimination(result, premises))
            elif step[0] == "elimination":
                _, result, rule, subject, blocks, premises, _ = step
                introduction = {"induction": "We use induction", "cases": "We distinguish the following cases",
                                "decomposition": "We decompose the following object"}[rule]
                if subject:
                    lead = introduction + {"induction": " on", "cases": " for", "decomposition": ""}[rule]
                    lines.extend(stated(lead, tex(subject)))
                else:
                    lines.append(introduction + "." if rule != "decomposition" else "We use the following decomposition.")
                for proof in blocks:
                    number = case_counts.get(case_path, 0) + 1
                    case_counts[case_path] = number
                    nested_path = (*case_path, number)
                    if len(blocks) > 1:
                        label = ".".join(map(str, nested_path))
                        lines.append(f"**Case {label}.**")
                    walk(proof.steps, nested_path)
                    if not proof.steps:
                        lines.extend(stated("Use the established result", tex(proof.conclusion)))
                lines.extend(conclude_elimination(result, premises))
            elif step[0] == "cases":
                _, result, split, cases = step
                lines.append("We distinguish the following cases.")
                if split:
                    lines.extend(stated("The alternatives follow from", tex(split)))
                for guard, branch in cases:
                    number = case_counts.get(case_path, 0) + 1
                    case_counts[case_path] = number
                    nested_path = (*case_path, number)
                    label = ".".join(map(str, nested_path))
                    lines.extend(stated(f"**Case {label}.**", tex(guard)))
                    walk(branch, nested_path)
                if key != cases_goal:
                    lines.extend(stated("The cases establish", proof_tex(key, result)))
                    visible_deduction = True
            elif step[0] == "exists":
                _, result, premise, witness, property, branch = step
                lines.extend(stated("From the existence hypothesis", tex(premise)))
                lines.extend(stated("choose", membership(tex(witness["name"]), witness["type"])))
                lines.extend(stated("such that", tex(property)))
                walk(branch, case_path)
                lines.extend(stated("For any such witness we have", proof_tex(key, result)))
                visible_deduction = True
            elif step[0] == "witness":
                _, result, witness, witness_type, property = step
                lines.append(display(r"\text{Witness}\quad " + membership(tex(witness), witness_type)))
                facts = premise_terms(key, (property, *data_premises) if shared else (property,))
                lines.append(display(r",\quad ".join(facts) + r"\quad\Longrightarrow\quad " + proof_tex(key, result)))
            elif step[0] == "conversion":
                _, expected, actual = step
                actual = conversions.get(id(item), actual)
                if key in summaries:
                    if summaries[key]:
                        side, expression = summaries[key]
                        lines.extend(stated(f"By definition, the {side}-hand side is", tex(expression)))
                    else:
                        lines.append(display(proof_tex(key, expected) + r"\quad\text{(By definition)}"))
                else:
                    if shared and same_checked_binders(key, actual, expected):
                        continue
                    if not same_bound_formula(actual, expected):
                        after = proof_tex(key, expected)
                        plain = []
                        before = premise_terms(key, (actual,), plain=plain)[0]
                        # Compare the printed expressions after graph projection,
                        # without the optional fact number decorating the premise.
                        if (plain or [before])[0] != after:
                            lines.append(display(before + r"\quad\Longrightarrow\quad " + after
                                                 + r"\quad\text{(By definition)}"))
                            visible_deduction = True
                        elif evidence_steps:
                            evidence_steps[key].pop("factReferences", None)
            elif step[0] == "contradiction":
                _, result, premise = step
                lines.append(display(premise_terms(key, (premise,))[0] + r"\quad\Longrightarrow\quad " + proof_tex(key, result)
                                     + r"\quad\text{(From a contradiction)}"))
                visible_deduction = True
            else:
                if step[0] == "application":
                    _, result, rule, _ = step
                    premises, rules, method = step_premises(step), (rule,), "By the cited result"
                else:
                    _, result, premises, rules, method = step
                if key in summaries:
                    premises, rule = summaries[key]
                    rules = (rule,)
                refs = {numbers.get(rule, rule) for rule in rules}
                premises = tuple(dict.fromkeys((*premises, *data_premises)))
                mechanical = False
                if shared and step[0] == "infer" and len(refs) >= 3:
                    try:
                        mechanical = scalar_relation(checked_term(key, result))
                    except Unsupported:
                        pass
                labels = reference_labels(refs, book, calculation=mechanical)
                definitions, aliases = (local_function_names(result, step[3])
                                        if merges is not None and local and step[0] == "application"
                                        else ((), {}))
                conclusion = tex_with_names(result, aliases) if aliases else proof_tex(key, result)
                if definitions:
                    named_arguments[key] = aliases
                    lines.extend(stated("Set", r",\quad ".join(definitions)))
                antecedent = ""
                if premises and key not in pointwise:
                    nearby = (recent_deductions if not definitions and (not data_premises or shared_sources)
                              and key not in summaries and key not in rewrite_chains else ())
                    inputs = premise_terms(key, premises, nearby)
                    if (evidence_steps and evidence_steps[key].get("factReferences")
                            and len(inputs) > 1 and sum(map(len, inputs)) > 150):
                        conclusion = (r"\begin{gathered}" + r", \\ ".join(inputs)
                                      + r" \\ \Longrightarrow\quad " + conclusion + r"\end{gathered}")
                    else:
                        antecedent = r",\quad ".join(inputs) + r"\quad\Longrightarrow\quad "
                if labels:
                    cited = (compact_citations(labels) if merges is not None
                             else ", ".join(f"[{label}]" for label in labels))
                    reason = f"By {cited}" if method == "By the cited result" else f"{method} using {cited}"
                    if key in pointwise:
                        if pointwise[key]:
                            lines.append(f"By {cited}, the pointwise equalities give the conclusion.")
                        else:
                            lines.extend(stated(f"By {cited}, the pointwise equalities give", conclusion))
                    elif application := specializations.get(key):
                        carriers = [tex(value, type_context=True) for _, value in application.get("carriers", ())]
                        choices = [tex_with_names(value, aliases) for _, value in application["substitutions"]]
                        signature = book.mapping[application["rule"]]["binders"]
                        count = sum(b.get("explicit") and b["kind"] == "var" for b in signature)
                        if not carriers and len(choices) == count and choices:
                            lines.extend(stated(f"Apply {cited} to", r",\quad ".join(choices)))
                        else:
                            lines.append(f"Apply {cited} with the following substitutions.")
                            if carriers:
                                lines.extend(stated("Use the carrier" if len(carriers) == 1 else "Use the carriers",
                                                    r",\quad ".join(carriers)))
                            if choices:
                                arguments = r",\quad ".join(
                                    tex(param) + r"\mapsto " + choice
                                    for (param, _), choice in zip(application["substitutions"], choices))
                                lines.extend(stated("Take", arguments))
                        lines.append(display(antecedent + conclusion))
                        visible_deduction = True
                    elif chain := rewrite_chains.get(key):
                        sides = [tex(side) for side in chain["sides"]]
                        if any(_LEAK_MARK.search(side) for side in sides):
                            lines.append(reason + ", we obtain:")
                            lines.append(display(antecedent + conclusion))
                        else:
                            lines.append("The simplification uses the following calculation.")
                            rows = []
                            for i, rules in enumerate(chain["rules"]):
                                cited_rules = references({numbers.get(rule, rule) for rule in rules}, book)
                                rows.append((sides[0] if i == 0 else "") + " &= " + sides[i + 1] + cited_rules)
                            lines.append(display(r"\begin{aligned}" + r" \\ ".join(rows) + r"\end{aligned}"))
                            if not chain["complete"] or premises:
                                lines.append("Thus we obtain")
                                lines.append(display(antecedent + conclusion))
                    else:
                        lines.append(reason + ", we obtain:")
                        lines.append(display(antecedent + conclusion))
                        visible_deduction = True
                else:
                    lines.append(display(antecedent + conclusion + r"\quad\text{(" + method + ")}"))
                    visible_deduction = True
            if evidence_steps and len(lines) > first_paragraph:
                if visible_deduction and (lines[-1].endswith("\n$$") or evidence_steps[key].get("goalLabel")):
                    entry = evidence_steps[key]
                    displayed[entry["id"]] = len(lines) - 1, entry
                    recent_deductions.append(entry["id"])
                else:
                    recent_deductions.clear()
            if owners is not None:
                for index in range(first_paragraph, len(lines)):
                    owners.setdefault(index, id(item))
    def finite_family(keys):
        # A single explicit parameter with no hidden arguments fixes the
        # domain. Never generalize from lookalike printed predicates.
        if len(keys) < 2:
            return None
        predicates, values = set(), set()
        for key in keys:
            entry = evidence_steps[key]
            try:
                tree, path, _, _ = expression_source.resolve(
                    entry["id"], entry["conclusions"][0], by_id, entry)
                term = tree.expression(path, checked_notation.get())
            except Unsupported:
                return None
            if term.op != "@" or len(term.args) != 2:
                return None
            head, value = term.args
            if head.args or value.args or not value.op.isdecimal():
                return None
            predicates.add(head.op)
            values.add(value.op)
        if len(predicates) != 1 or len(values) != len(keys):
            return None
        predicate, = predicates
        declaration = expression_source.declarations.get(predicate)
        if not declaration:
            return None
        signature = declaration["signature"]
        args = signature["binders"]
        if signature["body"] != "Prop" or len(args) != 1 or not args[0]["explicit"]:
            return None
        var = Expr("n")
        with scoped_notation(({"name": var.op, "type": args[0]["type"]},)):
            body = math_expr(Expr("@", (Expr(predicate), var)))
        return (r"\forall n\in \{" + ", ".join(sorted(values, key=lambda v: (len(v), v)))
                + r"\},\quad " + body)

    if representatives:
        lines.append("We first collect the facts used repeatedly below.")
        groups = {}
        for key, rules in representatives.items():
            groups.setdefault(rules, []).append(key)
        for rules, keys in groups.items():
            labels = reference_labels(rules, book)
            if labels:
                lines.append("By " + compact_citations(labels) + ", we obtain:")
            else:
                lines.append("By calculation,")
            family = finite_family(keys)
            if family:
                first = evidence_steps[keys[0]]
                first["groupedFacts"] = [evidence_steps[k]["id"] for k in keys]
                for key in keys:
                    entry = evidence_steps[key]
                    grouped[entry["id"]] = first["id"]
                    proof_tex(key, entry["conclusions"][0])
            for key in keys[:1] if family else keys:
                entry = evidence_steps[key]
                lines.append(display(family or proof_tex(key, entry["conclusions"][0])))
                displayed[entry["id"]] = len(lines) - 1, entry
                if owners is not None:
                    owners[len(lines) - 1] = key
        for sid in absorbed:
            if sid in shared_sources:
                by_id[sid]["sharedFact"] = shared_sources[sid]
            elif "combinedInto" not in by_id[sid]:
                by_id[sid]["internalCalculation"] = True
    walk(steps)
    if evidence_steps:
        number_facts(lines, displayed, evidence_steps, theorem_number)
    return lines


def number_facts(lines, displayed, entries, theorem_number):
    """Assign numbers in proof order once all visible uses are known."""
    uses = [ref for entry in entries.values() for ref in entry.get("factReferences", ())]
    if not uses:
        return
    required = {ref["establishedBy"] for ref in uses}
    prefix = f"F{theorem_number}." if theorem_number is not None else "F"
    labels = {}
    fact_number = 0
    for source, (index, producer) in displayed.items():
        if source in required:
            if producer.get("goalLabel"):
                labels[source] = producer["factLabel"] = producer["goalLabel"]
                continue
            fact_number += 1
            label = prefix + str(fact_number)
            labels[source] = producer["factLabel"] = label
            lines[index] = lines[index].removesuffix("\n$$") + r"\qquad\text{[" + label + "]}\n$$"
    for ref in uses:
        ref["label"] = labels[ref["establishedBy"]]
    for index, line in enumerate(lines):
        lines[index] = re.sub("\ue002([^\ue003]+)\ue003", lambda m: labels[m[1]], line)


def compact_conversions(scopes, entries):
    """Join adjacent conversions with a single consumer in the checked block."""
    uses = Counter(scope["establishedBy"] for scope in scopes)
    uses.update(p["establishedBy"] for step in entries.values() for p in step["premises"])
    keys = {step["id"]: key for key, step in entries.items()}
    replacements = {}
    for scope in scopes:
        for before, after in zip(scope["steps"], scope["steps"][1:]):
            if (before["kind"] == after["kind"] == "conversion" and uses[before["id"]] == 1
                    and len(before["premises"]) == len(after["premises"]) == 1
                    and after["premises"][0]["establishedBy"] == before["id"]):
                first, last = keys[before["id"]], keys[after["id"]]
                replacements[last] = replacements.get(first, before["premises"][0]["formula"])
                replacements[first] = None
    return replacements


def is_pointwise_equality(premise, conclusion):
    def underlying(mapping):
        return mapping.args[0] if mapping.op == "function-coercion" else mapping

    indices = []
    try:
        body = unparen(premise)
        while body.startswith("∀ "):
            split = split_at(body[2:], (", ",))
            if not split:
                return False
            binder, _, body = split
            variable = split_at(unparen(binder), (" : ",))
            if variable is None or not re.fullmatch(IDENTIFIER, variable[0]):
                return False
            indices.append(Expr(variable[0]))
            body = unparen(body)
        local, goal = arithmetic(body), arithmetic(conclusion)
    except Unsupported:
        return False
    return bool(indices) and local.op == goal.op == "=" and all(
        side.op == "@" and underlying(side.args[0]) == underlying(mapping) and side.args[1:] == tuple(indices)
        for mapping, side in zip(goal.args, local.args))


def definition_side(actual, expected):
    before, after = relation(" ".join(actual.split())), relation(" ".join(expected.split()))
    if not before or not after or before[1] != "=" or after[1] != "=":
        return None
    same_left = same_bound_formula(before[0], after[0])
    same_right = same_bound_formula(before[2], after[2])
    if same_left != same_right:
        return ("right", after[2]) if same_left else ("left", after[0])
    return None


def certified_rewrite_chains(graph, entries, origins):
    """Find two connected, cited equalities in the checked simplification certificate."""
    nodes = {node["id"]: node for node in graph["nodes"]}
    boundaries = {node["id"] for node in nodes.values() if node["kind"] in {"lambda", "let"}}
    transitivity = [node for node in nodes.values() if node.get("callee") == "Eq.trans"]

    def equality(formula):
        parts = relation(" ".join(formula.split()))
        return (parts[0], parts[2]) if parts and parts[1] == "=" else ()

    def inside(path, anchor):
        return path == anchor or path.startswith(anchor + "/")

    calculations = {}
    for key, entry in entries.items():
        original, anchors = origins[key]
        if original[0] != "infer" or original[4] != "By simplification" or len(original[3]) < 2:
            continue
        conclusion = equality(original[1])
        if not conclusion:
            continue
        choices = []
        for join in transitivity:
            at = join["id"]
            if not any(inside(at, anchor) and not any(inside(b, anchor) and inside(at, b)
                                                      for b in boundaries) for anchor in anchors):
                continue
            premises = [arg["source"] for arg in join["arguments"] if "source" in arg]
            if len(premises) != 2:
                continue
            left, right = (nodes[path] for path in premises)
            if any(leaf.get("callee") not in original[3] for leaf in (left, right)):
                continue
            first, second = equality(left["result"]), equality(right["result"])
            if not first or not second or not (same_bound_formula(first[1], second[0])
                                                and same_bound_formula(second[1], conclusion[1])):
                continue
            rules = [[rule for rule in original[3] if any(
                occurrence.get("callee") == rule and inside(occurrence["id"], path)
                for occurrence in nodes.values())] for path in premises]
            if set().union(*map(set, rules)) == set(original[3]):
                choices.append({"occurrence": at, "steps": premises,
                                "sides": [*first, second[1]], "rules": rules,
                                "complete": same_bound_formula(first[0], conclusion[0])})
        if len(choices) == 1:
            entry["rewriteChain"] = choices[0]
            calculations[key] = choices[0]
    return calculations


def compact_deductions(scopes, entries, origins, conversions, graph=None):
    """Fold a single-use deduction in its checked scope and retain its evidence."""
    uses = Counter(scope["establishedBy"] for scope in scopes)
    uses.update(p["establishedBy"] for step in entries.values() for p in step["premises"])
    keys = {step["id"]: key for key, step in entries.items()}
    summaries, subproof_conversions, folded = {}, {}, set()
    pointwise = {}
    for scope in scopes:
        for left, right, join in zip(scope["steps"], scope["steps"][1:], scope["steps"][2:]):
            first, second, last = (keys[s["id"]] for s in (left, right, join))
            a, b, end = (origins[k][0] for k in (first, second, last))
            if (a[0] != "application" or b[0] != "application" or end[0] != "infer"
                    or end[3:] != ((), "By transitivity")
                    or uses[left["id"]] != 1 or uses[right["id"]] != 1
                    or [p["establishedBy"] for p in join["premises"]] != [left["id"], right["id"]]):
                continue
            x, y, z = (relation(" ".join(step[1].split())) for step in (a, b, end))
            if not x or not y or not z or (x[0], x[2], y[2]) != (z[0], y[0], z[2]):
                continue
            if x[1] != y[1] or y[1] != z[1]:
                continue
            join["relationChain"] = {
                "sides": [x[0], x[2], y[2]], "relations": [x[1], y[1]], "rules": [a[2], b[2]],
                "premises": list(dict.fromkeys((*step_premises(a), *step_premises(b)))),
            }
            folded.update((first, second))
            left["displayedWith"] = right["displayedWith"] = join["id"]
        earlier = {}
        for previous, after in zip(scope["steps"], scope["steps"][1:]):
            earlier[previous["id"]] = previous
            last = keys[after["id"]]
            consumer = origins[last][0]
            before = previous
            if consumer[0] == "application" and consumer[2] in {"Iff.mp", "Iff.mpr"}:
                candidates = [earlier[p["establishedBy"]] for p in after["premises"]
                              if p["establishedBy"] in earlier and split_proposition(p["formula"], " <=> ")]
                if len(candidates) != 1:
                    continue
                before = candidates[0]
            first = keys[before["id"]]
            if uses[before["id"]] != 1 or not any(
                    p["establishedBy"] == before["id"] for p in after["premises"]):
                continue
            if first in folded or last in folded or first in summaries or last in conversions:
                continue
            source = origins[first][0]
            if consumer[0] == "conversion" and len(after["premises"]) == 1:
                if source[0] == "subproof":
                    subproof_conversions[first] = last, consumer[1], None
                elif source[0] == "infer" and source[2:] == ((), (), "By reflexivity"):
                    summaries[last] = ()
                elif source[0] in {"application", "infer"} and (side := definition_side(consumer[2], consumer[1])):
                    summaries[last] = side
                    continue
                else:
                    continue
            elif (source[0] == consumer[0] == "application" and len(after["premises"]) == 2
                  and consumer[2] in {"Iff.mp", "Iff.mpr"}):
                sides = split_proposition(source[1], " <=> ")
                if not sides:
                    continue
                given, target = sides if consumer[2] == "Iff.mp" else sides[::-1]
                other = next(p for p in after["premises"] if p["establishedBy"] != before["id"])
                if (comparison_formula(given) != comparison_formula(other["formula"])
                        or comparison_formula(target) != comparison_formula(consumer[1])):
                    continue
                premises = (p["formula"] for p in before["premises"])
                summaries[last] = (*premises, other["formula"]), source[2]
            else:
                continue
            # The conversion remains printed at the end of the subproof. Other
            # folds are represented by the consumer's existing evidence record.
            if first in subproof_conversions:
                folded.add(last)
            else:
                folded.add(first)
                before["displayedWith"] = after["id"]
    folded_conversions = {entries[item[0]]["id"]: key for key, item in subproof_conversions.items()}
    witnesses = {(arg["source"], arg["sourceType"], arg["type"]): arg["pointwiseConversion"]
                 for node in (graph or {}).get("nodes", ()) for arg in node.get("arguments", ())
                 if arg.get("defeq") is True and arg.get("pointwiseConversion")}
    by_scope = {scope["id"]: scope for scope in scopes}
    for scope in scopes:
        for before, after in zip(scope["steps"], scope["steps"][1:]):
            key = keys[after["id"]]
            if (before["id"] not in folded_conversions
                    or origins[key][0][0] != "application"
                    or uses[before["id"]] != 1
                    or len(after["premises"]) != 1 or after["premises"][0]["establishedBy"] != before["id"]):
                continue
            if is_pointwise_equality(after["premises"][0]["formula"], after["conclusions"][0]):
                pointwise[key] = after["id"] == scope["establishedBy"]
                parent = folded_conversions[before["id"]]
                conversion, conclusion, _ = subproof_conversions[parent]
                origin = origins[parent][0]
                witness = next((witnesses[path, origin[1], conclusion]
                                for path in entries[parent]["graphOccurrences"]
                                if (path, origin[1], conclusion) in witnesses), None)
                if not witness or witness["binders"] != [binder["name"] for binder in origin[2]]:
                    continue
                branch, = entries[parent]["branches"]
                child_steps = by_scope[branch]["steps"]
                if len(child_steps) != 1:
                    continue
                child = keys[child_steps[0]["id"]]
                reflexive = origins[child][0][0] == "infer" and origins[child][0][2:] == ((), (), "By reflexivity")
                subproof_conversions[parent] = conversion, conclusion, witness, child, reflexive
                if reflexive:
                    folded.add(child)
                    entries[child]["displayedWith"] = entries[conversion]["id"]
    return summaries, subproof_conversions, folded, pointwise


def compact_specializations(graph, paths, rules, book):
    """Find fully applied citations within the deduction's checked scope."""
    nodes = graph.get("nodes", ())
    scoped_bodies = tuple(node["id"] + "/body" for node in (*nodes, *graph.get("dataNodes", ()))
                          if node["kind"] in {"lambda", "forall", "let"})
    applications = []
    for node in nodes:
        rule = node.get("callee")
        occurrence = node["id"]
        if rule not in rules or len(node["arguments"]) != node.get("calleeArity"):
            continue
        anchors = [p for p in paths if occurrence == p or occurrence.startswith(p + "/")]
        if not anchors:
            continue
        anchor = max(anchors, key=len)
        if any(body.startswith(anchor + "/") and (occurrence == body or occurrence.startswith(body + "/"))
               for body in scoped_bodies):
            continue
        if reading := application_specialization(node, book):
            applications.append(reading)
    return applications


def application_specialization(node, book):
    rule, arguments = node["callee"], node["arguments"]
    binders = book.mapping.get(rule, {}).get("binders", ())
    if len(binders) != len(arguments) or len(arguments) != node.get("calleeArity"):
        return None
    explicit = [binder for binder in binders if binder.get("explicit") and binder["kind"] == "var"]
    carriers = tuple((binder["name"], arg["value"]) for binder, arg in zip(binders, arguments)
                     if binder["kind"] == "var" and not binder.get("explicit")
                     and not arg.get("instance") and "value" in arg
                     and (arg.get("typeArgument") or _CARRIER.fullmatch(arg.get("type", "")))
                     and not re.fullmatch(IDENTIFIER, unparen(arg["value"]))
                     and any(re.search(r"(?<![\w.])" + re.escape(binder["name"]) + r"(?![\w.])",
                                       given.get("type", "")) for given in explicit))
    substitutions = tuple((binder["name"], arg["value"]) for binder, arg in zip(binders, arguments)
                          if binder.get("explicit") and binder["kind"] == "var" and "value" in arg
                          and binder["name"] != arg["value"])
    reading = {"rule": rule, "occurrence": node["id"], "substitutions": substitutions,
               "conclusion": node["result"]}
    if carriers:
        reading["carriers"] = carriers
    return reading


def proof_specializations(graph, entries, origins, merges, book):
    if not book:
        return {}
    nodes = {node["id"]: node for node in graph["nodes"] if node.get("callee")}
    summaries, _, folded, pointwise = merges
    readings = {}
    for key in entries:
        origin, paths = origins[key]
        step = origin[3] if origin[0] == "uses_data" else origin
        if step[0] != "application" or any(key in plan for plan in (summaries, folded, pointwise)):
            continue
        candidates = [nodes[path] for path in paths if path in nodes and nodes[path]["callee"] == step[2]
                      and comparison_formula(nodes[path]["result"]) == comparison_formula(step[1])]
        if len(candidates) != 1 or not (reading := application_specialization(candidates[0], book)):
            continue
        if reading.get("carriers") or any(not re.fullmatch(IDENTIFIER, unparen(value))
                                          for _, value in reading["substitutions"]):
            entries[key]["specializations"] = [reading]
            readings[key] = reading
    return readings


def compact_closing_step(steps, scope, numbers, book, *, graph=None):
    """Keep each application in a closing deduction as a separate paragraph."""
    if len(steps) != 1 or steps[0][0] not in {"application", "infer"}:
        return None
    step = steps[0]
    record, = scope["steps"]
    premises = record["premises"]
    if any(p["establishedBy"] not in scope["assumptions"] for p in premises):
        return None
    if len(premises) == 1:
        try:
            before = arithmetic(premises[0]["formula"])
            after = arithmetic(step[1])
        except Unsupported:
            pass
        else:
            if before.op == after.op == "=" and before.args == after.args[::-1] and before != after:
                return ["The conclusion follows by symmetry of equality."]
    if step[0] == "application":
        rules, method = (step[2],), "By the cited result"
    else:
        _, _, _, rules, method = step
    if graph and rules and book:
        uses = compact_specializations(graph, record["graphOccurrences"], rules, book)
        if any(use["substitutions"] or use.get("carriers") for use in uses):
            record["specializations"] = uses
            reasons = []
            for rule in rules:
                labels = reference_labels({numbers.get(rule, rule)}, book)
                if not labels:
                    continue
                cited = ", ".join(f"[{label}]" for label in labels)
                applications = dict.fromkeys((use.get("carriers", ()), use["substitutions"], use["conclusion"])
                                             for use in uses if use["rule"] == rule)
                if not applications:
                    reasons.append(f"Use {cited}.")
                for carriers, substitutions, conclusion in applications:
                    if len(carriers) == 1:
                        reason = f"Apply {cited} with carrier\n\n{display(tex(carriers[0][1], type_context=True))}"
                    elif carriers:
                        choices = r",\quad ".join(tex(param) + r"\mapsto " + tex(value, type_context=True)
                                                   for param, value in carriers)
                        reason = f"Use the following carriers in {cited}\n\n{display(choices)}"
                    else:
                        reason = ""
                    if substitutions:
                        reading = r",\quad ".join(tex(param) + " = " + tex(value) for param, value in substitutions)
                        prefix = ("and" if len(carriers) == 1 else "taking") if reason else f"Apply {cited} with"
                        reason = "\n\n".join(filter(None, (reason, prefix, display(reading))))
                    elif not reason:
                        reason = f"By {cited}, we have"
                    if comparison_formula(conclusion) != comparison_formula(step[1]):
                        join = "\n\nto obtain\n\n" if carriers or substitutions else "\n\n"
                        reason += join + display(tex(conclusion))
                    elif not carriers and not substitutions:
                        reason = f"Use {cited}."
                    reasons.append(reason)
            if reasons:
                conclusion = "This gives the conclusion." if step[0] == "application" else (
                    "These rewrites give the conclusion." if "simplification" in method.lower()
                    else f"{method}, the conclusion follows.")
                return [*reasons, conclusion]
    labels = reference_labels({numbers.get(rule, rule) for rule in rules}, book)
    if labels:
        cited = ", ".join(f"[{label}]" for label in labels)
        method = f"By {cited}" if step[0] == "application" else f"{method} using {cited}"
    return [f"{method}, the conclusion follows."]


def article(row, events, numbers, *, fold_simp=True, book=None, evidence=None, compact=False):
    with scoped_notation(row.get("mathType", {}).get("binders", ())):
        return _article(row, events, numbers, fold_simp=fold_simp, book=book, evidence=evidence, compact=compact)


def _construction_links(graph, entries, owners, labels):
    """Follow only the proof arguments behind a displayed inference.

    In particular a let-value outside its dependency slice is not a use.
    Prefer the step that owns a path over a later step that consumes it.
    """
    nodes = {node["id"]: node for node in graph.get("nodes", ())}
    if not any(n.get("constructionUse") for n in nodes.values()):
        return {}
    ends = {key: i for i, key in owners.items()}
    seen = set()
    links = {}
    for key, index in sorted(ends.items(), key=lambda item: item[1]):
        step = entries[key]
        pending = list(step["graphOccurrences"])
        while pending:
            path = pending.pop()
            if path in seen or path not in nodes:
                continue
            seen.add(path)
            node = nodes[path]
            pending.extend(a["source"] for a in node.get("arguments", ()) if "source" in a)
            use = node.get("constructionUse")
            if not use:
                continue
            identity = use["object"], use["projection"], use["position"]
            label = labels.setdefault(identity, f"C{len(labels) + 1}")
            step.setdefault("constructionUses", []).append({**use, "path": path, "label": label})
            links.setdefault(index, {})[label] = None
    return links


def _audited_article(row, numbers, book, fold_simp, heading, evidence, compact, given):
    graph = row.get("premiseGraph", {})
    if not graph.get("checksDefeq"):
        raise ValueError("re-extract the Lean source to audit checked premise conversions")
    declaration = row["mathType"]
    binders, target = declaration["binders"], declaration["body"]
    origins = {}
    steps = body_deductions(graph, fold_simp, target=target, binders=binders, origins=origins)
    if steps is None:
        raise ValueError("could not project a complete proof block from the checked term")
    assumptions = [binder["type"] for binder in binders if binder["kind"] in {"hyp", "class"}]
    scopes, entries = [], {}
    check_block(target, steps, assumptions, compare=comparison_formula, evidence=(scopes, entries))
    if compact:
        steps, scopes, entries = share_deductions(
            graph, steps, origins, target, assumptions, comparison_formula, scopes, entries)
    for key, entry in entries.items():
        _, paths = origins[key]
        entry.update(graphOccurrences=paths, lines=[])
    owners = {}
    with scoped_proof_instances(graph, binders):
        closing = compact_closing_step(steps, scopes[0], numbers, book, graph=graph) if compact else None
        if closing:
            paragraphs = closing
            owners = dict.fromkeys(range(len(closing)), id(steps[0]))
        else:
            conversions = compact_conversions(scopes, entries) if compact else {}
            merges = compact_deductions(scopes, entries, origins, conversions, graph) if compact else None
            specializations = proof_specializations(graph, entries, origins, merges, book) if compact else None
            rewrite_chains = certified_rewrite_chains(graph, entries, origins) if compact else None
            symbols = notation_book.get()
            source = (ProofExpressions(graph, binders, symbols.declarations if symbols else {}, scopes)
                      if graph.get("resultExpressions") else None)
            shared = shared_closed_facts(source, scopes, entries, origins, numbers) if compact and source else None
            before = {}
            if shared:
                protected = set(conversions) | set().union(*merges)
                before = common_local_facts(source, scopes, entries, origins, shared, protected, numbers)
                calculation_chains(scopes, entries, origins, numbers, source, checked_notation.get(), shared, protected)
            if source:
                mark_refutations(source, scopes, entries, origins, numbers, checked_notation.get(), compact=compact)
            paragraphs = render_graph_proof(steps, numbers, book, owners=owners, conversions=conversions, shared=shared, move_before=before,
                                            expression_source=source, expression_log=evidence.setdefault("proofExpressions", []),
                                            merges=merges, binders=binders, specializations=specializations,
                                            rewrite_chains=rewrite_chains, evidence_steps=entries,
                                            theorem_number=numbers[row["name"]])
    if not paragraphs:
        paragraphs = ["The conclusion follows from the stated assumptions."]
    links = _construction_links(graph, entries, owners, book.construction_labels) if book else {}
    for index, labels in links.items():
        paragraphs[index] += "\n\nFor the construction, see " + ", ".join(f"[{s}]" for s in labels) + "."
    references_appendix = reference_section(book, evidence, compact=compact)
    placements = {}
    proof_offset = len(heading)
    if compact:
        visible = heading + paragraphs
        separate = notation_section(visible, given=given, references=references_appendix, placements=placements)
        heading = [part for i, text in enumerate(heading) for part in (text, *placements.get(i, ()))]
        heading.extend(separate)
        references_appendix = [part for i, text in enumerate(references_appendix, len(visible))
                               for part in (text, *placements.get(i, ()))]
    else:
        heading += notation_section(heading + paragraphs + references_appendix)
    heading.append("**Proof**")
    line = evidence["theoremLine"] + sum(part.count("\n") + 2 for part in heading)
    start = line
    proof = []
    for index, paragraph in enumerate(paragraphs):
        proof.append(paragraph)
        end = line + paragraph.count("\n")
        if index in owners:
            entries[owners[index]]["lines"].append([line, end])
        line = end + 2
        # Definitions are explanatory text, not additional deductions. Count
        # their lines without assigning them to any proof graph occurrence.
        for reading in placements.get(proof_offset + index, ()):
            proof.append(reading)
            line += reading.count("\n") + 2
    by_id = {e["id"]: e for e in entries.values()}
    for entry in entries.values():
        for sid in entry.get("groupedFacts", ()):
            by_id[sid]["lines"] = list(entry["lines"])
    if "proofExpressions" in evidence:
        printed = {e["id"] for e in entries.values() if e["lines"]}
        evidence["proofExpressions"] = [r for r in evidence["proofExpressions"] if r["step"] in printed]
    evidence.update(proofLines=[start, line - 2], scopes=scopes)
    return "\n\n".join(heading + proof + references_appendix)


def _article(row, events, numbers, *, fold_simp, book, evidence, compact):
    if "mathType" not in row:
        raise ValueError("This cache only contains a trace. Extract a new record from the Lean source.")
    declaration = row["mathType"]
    body = declaration["body"]
    params = [b for b in declaration["binders"] if b["kind"] != "hyp"]
    hypotheses = [b for b in declaration["binders"] if b["kind"] == "hyp"]
    label = short_doc(row.get("doc"))
    construction = row.get("construction")
    heading = ([f"**Construction [{construction['label']}]**"] if construction else
               [f"**Theorem {numbers[row['name']]}**" + (" " + label if label else "")])
    bs = declaration["binders"]
    symbols = notation_book.get()
    roots, tree = statement_roots({} if construction else row.get("premiseGraph", {}), bs,
                                  symbols.declarations if symbols else {})

    def statement_tex(binder=None):
        surface = binder["type"] if binder else body
        if not roots:
            return tex(surface)
        key = binder["id"] if binder else None
        if key not in roots:
            return tex(surface)
        path = roots[key]
        record = {"occurrence": path, "role": "hypothesis" if binder else "conclusion"}
        if evidence is not None:
            evidence.setdefault("statementExpressions", []).append(record)
        return graph_formula(surface, tree, path, record)

    individual = set() if compact else None
    displayed = [body] + ([construction["application"]] if construction else [])
    dependent = any(b["kind"] == "hyp" and any(
        re.search(r"(?<!\w)" + re.escape(b["name"]) + r"(?!\w)", s)
        for s in [x["type"] for x in bs[i+1:]] + displayed) for i,b in enumerate(bs))
    if dependent:
        given = [tex(b["name"]) + r"\colon " + statement_tex(b) if b["kind"] == "hyp"
                 else r",\quad ".join(conditions([b])) for b in bs]
        hypotheses = []
    else:
        given = conditions(params, individual=individual)
    if given:
        heading.append(display_context(given))
    if construction:
        heading.extend(["For the object", display(tex(construction["application"])), "we verify"])
        # Reflexivity can be the entire proof after substituting the data.
        # Show the original field type so the reader can see what reduced.
        required = construction.get("required")
        equality = relation(body)
        if (required and not hypotheses and equality and equality[1] == "="
                and equality[0] == equality[2] and required != body):
            original = tex(required)
            if not _LEAK_MARK.search(original) and original != tex(body):
                heading.extend([display(original), "Substituting the defining data gives"])
    conclusion = statement_tex()
    if hypotheses:
        def premise(binder):
            value = statement_tex(binder)
            if split_at(unparen(binder["type"]), (" => ", " <=> ", " ∨ ", " ∧ ")):
                return r"\bigl(" + value + r"\bigr)"
            return value
        antecedent = r",\quad ".join(map(premise, hypotheses))
        conclusion = antecedent + r"\quad\Longrightarrow\quad " + conclusion
    heading.append(display(conclusion))
    if row.get("objectInstances") and (symbols := notation_book.get()):
        # An implicit carrier is shared only when every checked occurrence in
        # the statement agrees. Do not specialize a general library reference.
        instances = {}
        for item in row["objectInstances"]:
            instances.setdefault((item["object"], item["position"]), set()).add(item["value"])
        for (name, position), values in instances.items():
            marker = symbols.used.get(name)
            entry = symbols.declarations.get(name, {})
            binders = entry.get("signature", {}).get("binders", ())
            if not marker or len(values) != 1 or "" in values or position >= len(binders):
                continue
            binder = binders[position]
            if binder["kind"] != "var" or binder.get("explicit") or not _CARRIER.fullmatch(binder["type"]):
                continue
            with scoped_notation(binders, fresh=True):
                parameter = tex(binder["name"])
            actual = tex(next(iter(values)), type_context=True)
            heading.append(display(r"\text{For }" + marker + r"\text{ in this statement, }" +
                                   parameter + " = " + actual))
            if evidence is not None:
                evidence.setdefault("objectInstances", []).append(
                    {"object": name, "position": position, "parameter": binder["name"], "value": next(iter(values))})
    if evidence is not None:
        return _audited_article(row, numbers, book, fold_simp, heading, evidence, compact,
                                individual.union(given) if compact else ())
    notation_at = len(heading)
    if plan := project_induction(row, fold_simp):
        index, _, (base_target, base), (variable, hypothesis, goal, step) = plan
        try:
            checked_induction(plan)
        except ValueError:
            heading += ["**Gap · Induction**", "A premise or conclusion of an induction branch is missing."]
            return "\n\n".join(heading)
        proof = [
            "**Proof**", *stated("We use induction on", tex(index)),
            "**Base case.**", *stated("We prove", tex(base_target)),
            *render_graph_proof(base, numbers, book),
            "**Induction step.**", *stated("Fix", membership(tex(variable), "ℕ")),
            *stated("Assume", tex(hypothesis)), *stated("We prove", tex(goal)),
            *render_graph_proof(step, numbers, book),
            "The base case and the induction step give the conclusion by induction.",
        ]
        references_appendix = reference_section(book)
        heading.extend(notation_section(heading + proof + references_appendix))
        return "\n\n".join(heading + proof + references_appendix)

    # Intermediates are typed proof expressions, not before/after tactic goals.
    def signature(bs):
        return [(b["kind"], b["type"], b["name"] if b["kind"] != "class" else None, b["value"]) for b in bs]
    roots = [s for s in events if len(s["before"]) == 1 and s["before"][0]["target"] == body
             and signature(s["before"][0]["binders"]) == signature(declaration["binders"])]
    root = max(roots, key=lambda s: s["span"]["endByte"] - s["span"]["startByte"], default=None)
    def binding(b):
        return (b["id"], b["name"], b["kind"], b["type"], b["value"])
    known = {binding(b) for b in root["before"][0]["binders"]} if root else set()
    header_scope = signature(declaration["binders"])

    def local_extras(goal):
        local = goal["binders"]
        if root:
            return [b for b in local if binding(b) not in known]
        common = 0
        for formal, actual in zip(header_scope, signature(local)):
            if formal != actual:
                break
            common += 1
        return local[common:]

    groups, binders, targets, witnesses, premises, proved = {}, {}, {}, {}, {}, {}
    branch_blocks, composite = {}, {}
    witness_lines, assumptions, normalized = {}, {}, {}
    verified_identities = set()
    reasons, entry_scopes, split_checks = {}, {}, []
    visible = set()
    simp_tokens = {"simp", "simp!", "simp?", "simp_all", "simpa", "simpa?", "dsimp", "dsimp!", "simp_rw"}
    events = sorted(events, key=lambda e: (e["span"]["endByte"], -e["span"]["startByte"]))
    simplifications = {}
    for event in events:
        before = event["before"]
        # A closed `simpa` can transport an already proved proposition.
        # Let the checked term prove that input before rendering the rewrite.
        if len(before) != 1 or event.get("token") not in simp_tokens - {"simpa", "simpa?"}:
            continue
        goal = before[0]
        if any(f["kind"] == "proved" and f["formula"] == goal["target"] for f in event["facts"]):
            key = (goal["id"], goal["target"])
            simplifications[key] = event
    simplify_lines = {}
    goal_cases = {}
    known_cases = {}
    case_number = 0

    def scope_for(goal):
        base = tuple(map(binding, local_extras(goal)))
        own = goal_cases.get(goal.get("id"))
        matching = {}
        for marker, context in known_cases.items():
            if context and set(context) <= set(base):
                matching.setdefault(context, []).append(marker)
        markers = [m for ms in matching.values() for m in ms
                   if (own is None and len(ms) == 1) or (own in ms and m == own)
                   or (own is not None and set(known_cases[m]) < set(known_cases[own]) and len(ms) == 1)]
        if own and own not in markers:
            markers.append(own)
        # Branch labels are part of the scope even when cases introduce no hypothesis.
        return base + tuple(markers)

    for s in sorted(events, key=lambda e: (e["span"]["startByte"], -e["span"]["endByte"])):
        for m in s.get("methods", []):
            if m["kind"] not in {"case_split", "induction"}:
                continue
            key = (m["kind"], tuple(m["branches"]))
            if key not in branch_blocks:
                label = "Induction" if m["kind"] == "induction" else "Case analysis"
                branches = {}
                headings = []
                parent = s["before"]
                shared = {binding(b) for b in parent[0]["binders"]} if len(parent) == 1 else set()
                for goal in s["after"] + s.get("entries", []):
                    if goal["id"] not in m["branches"] or goal["id"] in branches:
                        continue
                    extra = local_extras(goal)
                    guards = conditions([b for b in extra if binding(b) not in shared])
                    if m["kind"] == "case_split":
                        case_number += 1
                        case = f"Case {case_number}"
                        marker = ("case", goal["id"], case, None, None)
                        goal_cases[goal["id"]] = marker
                        known_cases[marker] = tuple(map(binding, extra))
                        headings.extend([f"**{case}.**", display_context(guards) if guards
                                         else display(tex(goal["target"]))])
                    else:
                        case = f"Induction branch {len(branches) + 1}"
                        headings.append(display((r",\quad ".join(guards) + r"\ \Longrightarrow\ " if guards else "")
                                                + tex(goal["target"])))
                    scope = scope_for(goal)
                    if m["kind"] == "case_split":
                        entry_scopes[scope] = case
                    branches[goal["id"]] = (scope, goal["target"], case)
                if branches and len(parent) == 1:
                    split_checks.append(((scope_for(parent[0]), comparison_formula(parent[0]["target"])),
                                         list(branches.values())))
                branch_blocks[key] = (["We distinguish the following cases.", *headings]
                                      if m["kind"] == "case_split" else ["**" + label + " · subgoals**", *headings])
    for s in events:
        if len(s["before"]) != 1:
            continue
        g = s["before"][0]
        extra = local_extras(g)
        scope = scope_for(g)
        binders[scope] = extra
        targets.setdefault(scope, []).append(g["target"])
        compressed = simplifications.get((g.get("id"), g["target"]))
        if compressed is not None:
            span = compressed["span"]
            start, end = s["span"]["startByte"], s["span"]["endByte"]
            if start <= span["startByte"] and end >= span["endByte"] or (
                    span["startByte"] <= start and span["endByte"] >= end):
                label = ("by definitional simplification" if compressed["token"].startswith("dsimp")
                         else "by simplification")
                named = {numbers.get(n, n) for local, n in compressed.get("using", []) if not local}
                proofs = {binding(b)[0]: b["type"] for b in g["binders"] if b["kind"] == "hyp"}
                used = next(f["hypotheses"] for f in compressed["facts"]
                            if f["kind"] == "proved" and f["formula"] == g["target"])
                prerequisites = [proofs[i] for i in used if i in proofs]
                simplify_lines.setdefault(scope, {})[g["target"]] = (label, named, prerequisites)
                if fold_simp:
                    continue
        facts = [f for f in s.get("facts", []) if f["kind"] == "proved"]
        for method in s.get("methods", []):
            if method["kind"] == "substitution" and method["premises"] and any(
                    f["formula"] == g["target"] for f in facts if f["kind"] == "proved"):
                facts.extend({"kind": "premise", "formula": p} for p in method["premises"])
                facts.append({"kind": "deduction", "formula": g["target"], "premises": method["premises"]})
            if "fact" not in method:
                continue
            f = s["facts"][method["fact"]]
            if method["kind"] == "normalization":
                normalized.setdefault(scope, set()).add(f["formula"])
                if all(b["kind"] == "hyp" for b in extra) and f["formula"] == g["target"] and any(
                        fact["formula"] == f["formula"] and fact.get("hypotheses") == [] for fact in facts
                        if fact["kind"] == "proved"):
                    verified_identities.add(f["formula"])
                facts.append({**f, "kind": "deduction"})
                continue
            if method["kind"] in {"witness", "conjunction_introduction"}:
                facts.extend({"kind": "premise", "formula": p["formula"], "name": p["name"]}
                             for p in f["sources"])
            if method["kind"] == "witness":
                w = f["witness"]
                line = r"\text{Witness}\quad " + membership(tex(w["value"]), w["type"])
                witness_lines.setdefault(scope, {})[line] = None
            if method["kind"] == "assumption" and any(b["id"] == f["binding"] for b in g["binders"]):
                assumptions.setdefault(scope, set()).add(f["formula"])
            if method["kind"] in {"squeeze", "transitivity", "disjunction_introduction"}:
                facts.extend({"kind": "premise", "formula": p} for p in f["premises"])
            if method["kind"] == "transitivity" and not numbers.get(f.get("name")):
                composite.setdefault(scope, set()).add(f["formula"])
                continue
            facts.append(f)
        for f in facts:
            if f["kind"] == "witness":
                origin = next((binding(b) for b in g["binders"] if b["id"] == f["from"]), None)
                witnesses[binding(f["property"])] = (binding(f["variable"]), origin)
                continue
            phrase = f["formula"]
            name = f.get("name")
            ref = numbers.get(name)
            if name and (f["kind"] == "deduction" or f["kind"] == "cited" and (
                    phrase == g["target"] or s.get("token") in simp_tokens and not fold_simp)):
                ref = ref if ref is not None else name
            if "?" in phrase or (phrase == body and not ref and f["kind"] != "deduction"):
                continue
            bucket = groups.setdefault(scope, {})
            premises.setdefault(scope, set()).update(f.get("premises", []))
            if f["kind"] == "proved":
                proved.setdefault(scope, set()).add(phrase)
            elif f["kind"] in {"cited", "deduction"}:
                reasons.setdefault((scope, comparison_formula(phrase)), []).append(f.get("premises", []))
            cites = bucket.setdefault(phrase, set())
            if ref:
                cites.add(ref)

    paragraphs = []
    shown_cases = set()

    def case_of(scope):
        return next((item for item in reversed(scope) if item[0] == "case"), None)

    scopes = list(dict.fromkeys([*groups, *simplify_lines]))
    scopes.sort(key=lambda scope: int(case_of(scope)[2].split()[-1]) if case_of(scope) else 0)
    for scope in scopes:
        facts = groups.get(scope, {})
        facts = {p: refs for p,refs in facts.items() if refs or p not in composite.get(scope, set())}
        # A rewrite inside a displayed expression need not be restated as a
        # separate identity. Keep numbered citations, premises and chain links.
        established = proved.get(scope, set())
        ends = {v for p in established if (r := relation(p)) for v in (r[0], r[2])}
        if established:
            facts = {p: refs for p,refs in facts.items() if refs or p in established or p in premises[scope]
                     or (r := relation(p)) and (r[0] in ends or r[2] in ends)}
        extra = binders[scope]
        case = case_of(scope)
        if scope in entry_scopes:
            printed = {comparison_formula(b["type"]) for b in extra if b["kind"] == "hyp"}
            facts = {p: refs for p, refs in facts.items() if refs or comparison_formula(p) not in printed}
        variables = [b for b in extra if b["kind"] == "var"]
        props = [b for b in extra if b["kind"] == "hyp"]
        # Lift substitutions under arithmetic operations. Each replacement is
        # an explicit variable equality in this scope; no binders or text substitution.
        defs = {}
        for b in props:
            eq = relation(b["type"])
            if eq and eq[1] == "=" and re.fullmatch(r"\w+", eq[0]):
                try:
                    defs[arithmetic(eq[0])] = arithmetic(eq[2])
                except Unsupported:
                    pass
        def replace(e):
            return defs.get(e, type(e)(e.op, tuple(replace(a) for a in e.args)))
        prefix = {}
        if defs:
            for goal in targets[scope]:
                goal_eq = relation(goal)
                if not goal_eq or goal_eq[1] != "=":
                    continue
                for fact in facts:
                    eq = relation(fact)
                    if not eq or eq[1:] != goal_eq[1:] or eq[0] == goal_eq[0]:
                        continue
                    try:
                        if replace(arithmetic(goal_eq[0])) == arithmetic(eq[0]):
                            prefix[goal_eq[0] + " = " + eq[0]] = set()
                            break
                    except Unsupported:
                        continue
                if prefix:
                    break
        prior = {p: cites for p,cites in facts.items() if p in premises.get(scope, ())}
        rest = {p: cites for p,cites in facts.items() if p not in prior}
        shown = set()
        inferences = []
        lines = (list(witness_lines.get(scope, {})) + calc_lines(prior, body, shown, inferences, book)
                 + calc_lines({**prefix, **rest}, body, shown, inferences, book))
        if inferences:
            reasons.setdefault((scope, comparison_formula(body)), []).extend(inferences)
        for formula, (label, citations, prerequisites) in simplify_lines.get(scope, {}).items():
            if formula not in shown:
                lines.append(tex(formula) + r"\quad\text{(" + label + ")}" + references(citations, book))
            reasons.setdefault((scope, comparison_formula(formula)), []).append(prerequisites)
            shown.add(formula)
        visible.update((scope, comparison_formula(formula)) for formula in shown)
        if body in normalized.get(scope, ()) and lines == [tex(body)]:
            lines[0] += r"\quad\text{(algebraic simplification)}"
        for prop in assumptions.get(scope, ()):
            standalone = tex(prop)
            lines = [line + r"\quad\text{(hyp.)}" if line == standalone else line for line in lines]
        if not lines:
            continue
        if case and case not in shown_cases:
            paragraphs.append(f"**{case[2]}.**")
            shown_cases.add(case)
        if scope in entry_scopes:
            paragraphs.extend(display(line) for line in lines)
            continue
        if not extra:
            paragraphs.extend(display(line) for line in lines)
            continue
        pairs = [witnesses.get(binding(b)) for b in props]
        choice = (pairs and all(p and p[1] in known for p in pairs)
                  and {p[0] for p in pairs} == set(map(binding, variables))
                  and len(props) + len(variables) == len(extra))
        if choice:
            prefix = r"\exists " + r",\quad ".join(conditions(variables)) + r":\quad "
            lines.insert(0, r",\quad ".join(conditions(props)))
        else:
            prefix = r",\quad ".join(conditions(extra)) + r"\quad\Longrightarrow\quad "
        group = r" \\ ".join(lines)
        paragraphs.append(display(prefix + r"\left\{\begin{gathered}" + group + r"\end{gathered}\right."))
    available = {scope: {comparison_formula(h["type"]) for h in bs if h["kind"] == "hyp"}
                 for scope, bs in binders.items()}
    given_hypotheses = {comparison_formula(h["type"]) for h in declaration["binders"] if h["kind"] == "hyp"}
    for scope in available:
        available[scope].update(given_hypotheses)
    available.setdefault((), given_hypotheses)
    gaps = (coverage_gaps(row, visible, reasons, available, split_checks, comparison_formula)
            if paragraphs or split_checks or compound_premises(row) else [])
    connective, components = compound_arguments(row)
    assumptions_at_root = [binder["type"] for binder in bs if binder["kind"] in {"hyp", "class"}]
    recover_structure = book and bool(book.structured.intersection(book.used))
    graph = row.get("premiseGraph", {})
    recover_data = any(node["kind"] == "proof" and node["id"].startswith("root/")
                       for node in graph.get("dataNodes", ()))
    recover_law = any("proofField" in node and node["id"].split("/", 1)[0] == "root" for node in graph.get("nodes", ()))
    needs_graph = recover_data or bool(gaps) or not paragraphs or recover_structure
    if graph and (needs_graph or recover_law):
        origins = None if needs_graph else {}
        projected = body_deductions(graph, fold_simp, verified_identities, target=body, binders=bs, origins=origins)
        if origins is not None and not any((s[3] if s[0] == "uses_data" else s)[0] == "stated_law"
                                           for s, _ in origins.values()):
            projected = None
        if projected is not None:
            try:
                check_block(body, projected, assumptions_at_root, compare=comparison_formula)
            except ValueError:
                projected = None
        if projected is not None:
            if book:
                book.used.clear()
            with scoped_proof_instances(graph, bs):
                paragraphs = render_graph_proof(projected, numbers, book, binders=bs) or ["The conclusion is a hypothesis."]
            branch_blocks = {}
            gaps = []
        elif recover_data:
            gaps.append(("Data obligation", body))
        elif needs_graph and connective == "Iff.intro":
            for index, argument in enumerate(components, 1):
                gap = (f"Expected component {index}", argument["sourceType"])
                if gap not in gaps:
                    continue
                block = body_deductions(graph, fold_simp, verified_identities, component=argument["source"])
                if block is None:
                    continue
                try:
                    check_block(argument["type"], block.steps, assumptions_at_root, compare=comparison_formula)
                except ValueError:
                    continue
                paragraphs.append(f"**Direction {index}.**")
                with scoped_proof_instances(graph, bs):
                    paragraphs += (render_graph_proof(block.steps, numbers, book, binders=bs) or
                                   stated("Use the hypothesis", tex(block.conclusion)))
                gaps.remove(gap)
            if not gaps:
                gaps.append(("Main conclusion", body))
    heading.extend(part for block in branch_blocks.values() for part in block)
    if paragraphs:
        if any(f["kind"] == "witness" for s in events for f in s.get("facts", [])) and root and any(
                f.get("formula") == body and f["kind"] == "proved" for s in roots for f in s["facts"]):
            paragraphs.append(display(r"\therefore\quad " + tex(body)))
        heading += ["**Partial proof**" if gaps else "**Proof**", *paragraphs]
    else:
        refs = sorted({numbers[n] for n in row["uses"] if n in numbers})
        heading.append("**Gap**" + (" " + ", ".join(f"[{n}]" for n in refs) if refs else ""))
    for label, formula in gaps:
        heading += [f"**Gap · {label}**", display(tex(formula))]
    references_appendix = reference_section(book)
    heading[notation_at:notation_at] = notation_section(heading + references_appendix)
    return "\n\n".join(heading + references_appendix)
