"""Expressions shared by proof readers and mathematical typesetting."""

from bisect import bisect_left
from dataclasses import dataclass, field, replace
import re
from notation import (BIG_OPERATORS, DELIMITERS, ENDPOINT_DELIMITERS, FUNCTIONS, IDENTIFIER, INFIX, LOGICAL,
                      MODULAR_MARKERS,
                      POSTFIX, PREFIX, RIGHT_ASSOCIATIVE, SETS, SYNTAX_TOKENS)


NAME = re.compile(IDENTIFIER)
MATH_TOKEN = re.compile("|".join((*map(re.escape, SYNTAX_TOKENS), IDENTIFIER, r"\d+", r"[^\s]")))


class Unsupported(ValueError):
    pass


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()
    frame: tuple = field(default=(), compare=False, repr=False)

    def tex(self):
        if not self.args:
            return self.op
        a, *rest = [x.tex() for x in self.args]
        if self.op == "degree":
            return rf"\deg\left({a}\right)"
        if self.op == "derivative":
            return a + "'" if not self.args[0].args else rf"\left({a}\right)'"
        if self.op == "wronskian":
            return f"W({a},{rest[0]})"
        if self.op == "max":
            return rf"\max\{{{a},{rest[0]}\}}"
        if self.op == "^":
            base = rf"\left({a}\right)" if self.args[0].args else a
            return base + "^{" + rest[0] + "}"
        if self.op in ("∧", "∨"):
            sign = r"\land " if self.op == "∧" else r"\lor "
            return rf"\left({a}{sign}{rest[0]}\right)"
        sign = {"*": r"\,", "≠": r"\ne ", "∣": r"\mid ", "≤": r"\le "}.get(self.op, self.op)
        operands = [rf"\left({v.tex()}\right)" if v.op in {"+", "-"} and
                    (self.op == "*" or (self.op == "-" and i == 1)) else v.tex()
                    for i, v in enumerate(self.args)]
        return sign.join(operands)


def node(op, *args):
    return Expr(op, args)


def degree(x):
    return node("degree", x)


def math(x):
    return "$" + x.tex() + "$"


@dataclass(frozen=True)
class CheckedOperator:
    declaration: str
    start: int
    stop: int
    operands: tuple
    type_application: bool
    frame: tuple
    alternatives: tuple = ()
    roles: tuple = ()
    routes: tuple = ()

    def map_ranges(self, remap):
        start, stop = remap(self.start, self.stop)
        return replace(self, start=start, stop=stop, operands=tuple(remap(a, b) for a, b in self.operands))


def _notation_view(text):
    """Match equivalent whitespace and enclosing parentheses without losing character positions."""
    spans = list(MATH_TOKEN.finditer(text))
    first, last = 0, len(spans)
    while last - first >= 2 and spans[first][0] == "(" and spans[last - 1][0] == ")":
        depth = 0
        for end in range(first, last):
            depth += (spans[end][0] == "(") - (spans[end][0] == ")")
            if depth == 0:
                break
        if end != last - 1 or depth != 0:
            break
        first, last = first + 1, last - 1
    kept = spans[first:last]
    return (tuple(span[0] for span in kept),
            [i for span in kept for i in range(span.start(), span.end())])


def _operator_frame(surface, record):
    if "frame" in record:
        return tuple(record["frame"])
    # Earlier IR stored a single marker, before, between or after the operands.
    written = sorted(record["operands"], key=lambda arg: arg["start"])
    edges = [(record["start"], written[0]["start"])]
    edges += [(a["stop"], b["start"]) for a, b in zip(written, written[1:])]
    edges.append((written[-1]["stop"], record["stop"]))
    frame = [surface[a:b].strip() for a, b in edges]
    frame[0] = frame[0].lstrip("(").strip()
    frame[-1] = frame[-1].rstrip(")").strip()
    return tuple(frame)


def valid_scope(op, args):
    # A split lambda has exactly one body. Its fragments belong to the same
    # argument, even if another operand is printed between the name and body.
    if (len(op.frame) != len(args) + 1 or op.roles[0] != "binder"
            or op.roles.count("binder") != 1 or op.roles.count("body") != 1
            or op.roles.count("domain") > 1 or "domain" in op.roles and op.roles[1] != "domain"):
        return False
    for i, ((path, via), role) in enumerate(zip(op.routes, op.roles)):
        if (not path or path[0] != args[i]["position"] or len(path) != len(via) + 1
                or any(type(n) is not int or n < 0 for n in path)
                or any(not isinstance(n, str) or not n for n in via)
                or role not in {"binder", "body", "domain", "argument"}
                or i and op.operands[i - 1][1] > op.operands[i][0]):
            return False
        if role != "argument" and path != (args[0]["position"],):
            return False
        if role == "argument" and path[0] == args[0]["position"]:
            return False
    return True


class CheckedNotation:
    """Use Lean's spans only in the complete corresponding formula."""

    def __init__(self, formulas):
        self.formulas = {}
        # A template supplies typography only. The statement graph supplies
        # all operands and their binding identities. Never guess among frames.
        self.layouts = {}
        self.invalid = set()
        for surface, records in formulas.items():
            tokens, positions = _notation_view(surface)
            if not positions:
                continue
            indexed = self.formulas.setdefault(tokens, {})
            def normalize(start, stop):
                return bisect_left(positions, start), bisect_left(positions, stop)
            for record in records:
                if not record["operands"]:
                    continue
                args = record["operands"]
                roles = tuple(a.get("role", "argument") for a in args)
                scoped = any(role != "argument" for role in roles)
                if not scoped:
                    args = sorted(args, key=lambda a: a["position"])
                operands = tuple((a["start"], a["stop"]) for a in args)
                routes = tuple((tuple(a.get("path", [a["position"]])), tuple(a.get("via", ()))) for a in args)
                operator = CheckedOperator(record["declaration"], record["start"], record["stop"], operands,
                                           record["typeApplication"], _operator_frame(surface, record),
                                           roles=roles if scoped else (), routes=routes if scoped else ())
                if (scoped and not valid_scope(operator, args)
                        or not scoped and any(route != ((a["position"],), ()) for a, route in zip(args, routes))):
                    self.invalid.add(operator.declaration)
                    indexed[normalize(operator.start, operator.stop)] = None
                    continue
                operator = operator.map_ranges(normalize)
                extent = operator.start, operator.stop
                if not all(operator.start <= a < b <= operator.stop and (a, b) != extent
                           for a, b in operator.operands):
                    indexed[extent] = None
                    self.invalid.add(operator.declaration)
                    continue
                order = {span: i for i, span in enumerate(sorted(operator.operands))}
                if len(order) == len(operator.operands):
                    template = replace(operator, start=0, stop=len(order),
                                       operands=tuple((order[s], order[s] + 1) for s in operator.operands),
                                       routes=routes)
                    self.layouts.setdefault(operator.declaration, set()).add(template)
                previous = indexed.setdefault(extent, operator)
                if previous != operator and previous is not None:
                    indexed[extent] = common_operator(previous, operator)

    def operators(self, text):
        tokens, positions = _notation_view(text)
        operators = self.formulas.get(tokens, {}).values()
        if any(op is None for op in operators):
            raise Unsupported("ambiguous or invalid checked operator ranges")
        return tuple(op.map_ranges(lambda a, b: (positions[a], positions[b - 1] + 1)) for op in operators)


def _math_tokens(text, checked):
    """Use checked applications as atoms before tokenizing the surrounding text."""
    tokens, spans, operators = [], [], {}

    def scan(begin, end):
        for match in MATH_TOKEN.finditer(text, begin, end):
            tokens.append(match[0])
            spans.append(match.span())

    stop = 0
    enclosing = None
    for operator in sorted(checked, key=lambda op: (op.start, -op.stop)):
        if operator.start < stop:
            if operator.stop > stop:
                raise Unsupported("overlapping checked operator ranges")
            if not any(a <= operator.start < operator.stop <= b for a, b in enclosing.operands):
                raise Unsupported("checked operator is outside the enclosing operands")
            continue
        scan(stop, operator.start)
        operators[len(tokens)] = operator
        tokens.append("")
        spans.append((operator.start, operator.stop))
        stop = operator.stop
        enclosing = operator
    scan(stop, len(text))
    return tokens, spans, operators


def _checked_expression(operator, operand):
    name, frame = operator.declaration, operator.frame
    values = tuple(operand(a, b) for a, b in operator.operands)
    if operator.roles:
        if values[0].args or not NAME.fullmatch(values[0].op):
            raise Unsupported("invalid checked binder variable")
        return Expr("checked-binder", (Expr(name), *(node(role, value)
                    for role, value in zip(operator.roles, values))), frame)
    if name in FUNCTIONS and len(values) == FUNCTIONS[name][0]:
        return node(name, *values)
    # Reuse the conventional layout of a complete checked frame. The native
    # grammar supplies the spelling, while Lean supplies grouping and arity.
    written = tuple(value for _, value in sorted(zip(operator.operands, values), key=lambda item: item[0]))
    if len(written) == 2 and len(frame) == 3 and not frame[0] and not frame[2] and frame[1] in (INFIX | LOGICAL):
        return node(frame[1], *written)
    if len(written) == 1 and len(frame) == 2:
        left, right = frame
        if left in DELIMITERS and right == DELIMITERS[left][0]:
            return node("delimited", Expr(left), *written)
        if not left and right in POSTFIX:
            return node("postfix", Expr(right), *written)
        if left and not right:
            if left in PREFIX:
                return node(PREFIX[left], *written)
            if left in {"-", "¬"}:
                return node("negative" if left == "-" else left, *written)
    return Expr("checked-type" if operator.type_application else "checked-operator",
                (Expr(name), *values), frame if list(operator.operands) == sorted(operator.operands) else ())


def common_operator(left, right):
    """Accept multiple declarations only for the same conventional layout."""
    if left.roles or right.roles:
        return None
    if (left.operands, left.frame, left.type_application) != (
            right.operands, right.frame, right.type_application):
        return None
    operands = {extent: Expr(f"operand{i}") for i, extent in enumerate(left.operands)}
    read_operand = lambda start, stop: operands[start, stop]
    reading = _checked_expression(left, read_operand)
    if reading.op in {"checked-type", "checked-operator"} or reading != _checked_expression(right, read_operand):
        return None
    alternatives = tuple(dict.fromkeys((*left.alternatives, left.declaration, right.declaration)))
    return replace(left, alternatives=alternatives)


def parse(text, variables, *, plain=False, checked=()):
    """Parse printed mathematical expressions, or the legacy polynomial subset."""
    if plain:
        tokens, spans, by_start = _math_tokens(text, checked)
    else:
        tokens = re.findall(r"\w+|[^\s]", text.replace("Polynomial.", ""))
        spans, by_start = [], {}
    pos = 0
    arity = {name: spec[0] for name,spec in FUNCTIONS.items()} if plain else {"wronskian": 2, "derivative": 1, "max": 2}
    precedence = {"∨": 0, "∧": 1, "∣": 2, "=": 2, "≠": 2, "≤": 2, "<": 2, "+": 3, "-": 3, "*": 4, "^": 5}
    if plain:
        precedence = {name: spec[0] for name, spec in (INFIX | LOGICAL).items()}
    minimum_precedence = -2 if plain else 0
    def checked_operand(begin, end):
        nested = tuple(op.map_ranges(lambda a, b: (a - begin, b - begin))
                       for op in checked if begin <= op.start < op.stop <= end)
        return parse(text[begin:end], variables, plain=True, checked=nested)

    def peek():
        return tokens[pos] if pos < len(tokens) else None

    def take():
        nonlocal pos
        if pos == len(tokens):
            raise Unsupported("Unexpected end of formula")
        pos += 1
        return tokens[pos-1]

    def expect(expected):
        actual = take()
        if actual != expected:
            raise Unsupported(f"expected {expected!r}, got {actual!r}")

    def bound_name():
        name = take()
        if not NAME.fullmatch(name):
            raise Unsupported("expected a bound variable: " + name)
        return Expr(name)

    def binder():
        if peek() == "(":
            take()
            name = bound_name()
            expect(":")
            type_expr = binary(minimum_precedence)
            expect(")")
            return node("typed", name, type_expr)
        return bound_name()

    def atom():
        nonlocal pos
        operator = by_start.get(pos)
        op = take()
        if operator:
            value = _checked_expression(operator, checked_operand)
        elif op == "(" or plain and op == "⟨":
            values = [binary(minimum_precedence)]
            if plain and op == "(" and peek() in {":", ":="}:
                kind = "ascribed" if take() == ":" else "named"
                values = [node(kind, values[0], binary(minimum_precedence))]
            while plain and tokens[pos:pos+1] == [","]:
                pos += 1
                values.append(binary(minimum_precedence))
            value = (values[0] if len(values) == 1 else node("tuple", *values)) if op == "(" else node("angle", *values)
            expect(")" if op == "(" else "⟩")
        elif plain and op in BIG_OPERATORS:
            index = binder()
            if peek() in {"∈", "in"}:
                take()
                index = node("∈", index, binary(minimum_precedence))
            if peek() == "with":
                take()
                index = node("filtered-index", index, binary(minimum_precedence))
            expect(",")
            # Mathlib big operators delimit their bodies above addition (term:67).
            value = node(op, index, binary(precedence["*"]))
        elif plain and op in DELIMITERS:
            value = node("delimited", Expr(op), binary(minimum_precedence))
            expect(DELIMITERS[op][0])
        elif plain and op in ENDPOINT_DELIMITERS:
            layout, *closing = ENDPOINT_DELIMITERS[op]
            left = binary(minimum_precedence)
            expect(",")
            right = binary(minimum_precedence)
            for token in closing:
                expect(token)
            value = node(layout, left, right)
        elif plain and op in {"if", "bif"}:
            name = None
            if op == "if" and pos + 1 < len(tokens) and NAME.fullmatch(tokens[pos]) and tokens[pos+1] == ":":
                name = bound_name()
                expect(":")
            condition = binary(minimum_precedence)
            if take() != "then":
                raise Unsupported("missing conditional branch")
            yes = binary(minimum_precedence)
            if take() != "else":
                raise Unsupported("missing alternative branch")
            no = binary(minimum_precedence)
            value = node("if-proof", name, condition, yes, no) if name else node(op, condition, yes, no)
        elif plain and op in {"let", "have"}:
            var = Expr(take())
            if take() != ":=":
                raise Unsupported("missing local definition")
            rhs = binary(minimum_precedence)
            if take() != ";":
                raise Unsupported("missing scope after local definition")
            value = node("let", var, rhs, binary(minimum_precedence))
        elif plain and op == "{":
            first = binary(minimum_precedence)
            if peek() == ":":
                take()
                first = node("∈", first, binary(minimum_precedence))
            if peek() == ":=":
                fields = []
                while True:
                    expect(":=")
                    fields.append(binary(minimum_precedence))
                    if peek() != ",":
                        break
                    take()
                    bound_name()
                value = node("record", *fields)
            elif peek() in {"|", "//"}:
                take()
                value = node("set", first, binary(minimum_precedence))
            else:
                items = [first]
                while peek() == ",":
                    take()
                    items.append(binary(minimum_precedence))
                value = node("finite-set", *items)
            expect("}")
        elif plain and op == "fun":
            binders = []
            while peek() != "=>":
                binders.append(binder())
            expect("=>")
            if not binders:
                raise Unsupported("missing function parameter")
            value = node("lambda", *binders, binary(minimum_precedence))
        elif plain and op == "match":
            subjects = [binary(minimum_precedence)]
            while peek() == ",":
                take()
                subjects.append(binary(minimum_precedence))
            expect("with")
            cases = []
            while peek() == "|":
                take()
                patterns = [binary(0)]
                while peek() == ",":
                    take()
                    patterns.append(binary(0))
                if len(patterns) != len(subjects):
                    raise Unsupported("match pattern has the wrong number of components")
                expect("=>")
                pattern = patterns[0] if len(patterns) == 1 else node("tuple", *patterns)
                cases.append(node("match-case", pattern, binary(minimum_precedence)))
            if not cases:
                raise Unsupported("match expression has no cases")
            subject = subjects[0] if len(subjects) == 1 else node("tuple", *subjects)
            value = node("match", subject, *cases)
        elif plain and op in {"∀", "∃", "Π", "Σ", "Σ'"}:
            bounds = [binder()]
            while peek() is not None and NAME.fullmatch(peek()) and peek() != "s.t.":
                bounds.append(binder())
            if peek() == ":":
                take()
                typ = binary(minimum_precedence)
                bounds = [node("typed", name, typ) for name in bounds]
            elif op in {"∀", "∃"} and peek() in {"∈", "∉"}:
                comparison = take()
                domain = binary(minimum_precedence)
                bounds = [node(comparison, name, domain) for name in bounds]
            if take() not in {",", "s.t."}:
                raise Unsupported("missing quantifier body")
            value = node(op, *bounds, binary(minimum_precedence))
        elif plain and op == "[":
            if peek() == "]":
                take()
                value = Expr("[]")
            else:
                items = [binary(minimum_precedence)]
                while peek() == ",":
                    take()
                    items.append(binary(minimum_precedence))
                expect("]")
                value = node("list", *items)
        elif plain and op == "¬":
            value = node(op, binary(2))
        elif plain and op in PREFIX:
            value = node(PREFIX[op], atom())
        elif plain and op == "-":
            value = node("negative", binary(precedence["^"]))
        elif plain and op == "-[":
            value = node("negative", binary(minimum_precedence))
            expect("]")
        elif plain and op == "⋯":
            value = Expr("omitted-proof")
        elif not plain and op in arity:
            value = node(op, *(atom() for _ in range(arity[op])))
        elif op in variables or op.isdecimal() or plain and (op in SETS or NAME.fullmatch(op)):
            value = Expr(op)
        else:
            raise Unsupported("Missing notation rule for " + op)
        while plain:
            if not value.args and NAME.fullmatch(value.op) and tokens[pos:pos+2] == [".", "{"]:
                take()
                take()
                levels = [binary(minimum_precedence)]
                while peek() == ",":
                    take()
                    levels.append(binary(minimum_precedence))
                expect("}")
                value = node("universe", value, *levels)
            elif peek() == "." and pos + 1 < len(tokens) and tokens[pos+1].isdecimal():
                take()
                value = node("projection", Expr(take()), value)
            elif peek() in POSTFIX:
                value = node("postfix", Expr(take()), value)
            elif peek() == "[X]":
                take()
                value = node("polynomial-ring", value)
            elif (peek() == "[" and spans[pos-1][1] == spans[pos][0]
                  and pos + 1 < len(tokens) and tokens[pos+1] not in MODULAR_MARKERS):
                take()
                index = binary(minimum_precedence)
                expect("]")
                suffix = take() if peek() in {"?", "!"} and spans[pos-1][1] == spans[pos][0] else ""
                value = node("index" + suffix, value, index)
            else:
                break
        while not plain and tokens[pos:pos+1] == ["."]:
            pos += 1
            field = take()
            if field == "degree":
                value = degree(value)
            elif field == "wronskian":
                value = node(field, value, atom())
            else:
                raise Unsupported("Missing notation rule for " + field)
        return value

    def application():
        lhs = atom()
        if plain:
            args = []
            while (token := peek()) is not None and token not in {"then", "else", "in", "s.t.", "with"} and (
                    token in {"(", "[", "{", "⟨", "⋯", "-["} or token in ENDPOINT_DELIMITERS
                     or token in DELIMITERS and token != "|"
                     or token in PREFIX or token in SETS or token.isdecimal() or pos in by_start
                    or NAME.fullmatch(token)):
                if token == "[" and pos + 1 < len(tokens) and tokens[pos + 1] in MODULAR_MARKERS:
                    break
                args.append(atom())
            if args:
                if not lhs.args and arity.get(lhs.op) == len(args):
                    lhs = node(lhs.op, *args)
                else:
                    lhs = node("@", lhs, *args)
        return lhs

    def binary(minimum):
        nonlocal pos
        lhs = application()
        while pos < len(tokens) and tokens[pos] in precedence and precedence[tokens[pos]] >= minimum:
            op = take()
            rhs_min = precedence[op] if op in RIGHT_ASSOCIATIVE else precedence[op] + 1
            rhs = binary(rhs_min)
            if op == "≡":
                expect("[")
                if take() not in MODULAR_MARKERS:
                    raise Unsupported("expected a modular congruence suffix")
                modulus = binary(minimum_precedence)
                expect("]")
                lhs = node("congruence", lhs, rhs, modulus)
            else:
                lhs = node(op, lhs, rhs)
        return lhs

    result = binary(minimum_precedence)
    if pos != len(tokens):
        raise Unsupported("Could not parse the entire formula")
    return result
