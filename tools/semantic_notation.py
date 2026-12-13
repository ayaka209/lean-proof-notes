"""Conservative readings of checked declarations. Never copy TeX from docs."""

from collections import Counter
import re


def interval_frame(name, entry, args, doc):
    """Use documented delimiters only when the defining predicate agrees."""
    if len(args) != 2 or args[0]["type"] != args[1]["type"]:
        return None
    eq = entry.get("equation") or {}
    explicit = [b for b in eq.get("binders", ()) if b.get("explicit")]
    if (name not in eq.get("dependencies", ()) or
            [(b["name"], b["type"]) for b in explicit] != [(b["name"], b["type"]) for b in args]):
        return None
    a, b = (x["name"] for x in args)
    if a == b or not all(x.isidentifier() for x in (a, b)):
        return None
    prefix = f"{name} {a} {b} = "
    body = " ".join(eq.get("body", "").split())
    if not body.startswith(prefix):
        return None
    m = re.fullmatch(r"\{(\w+) \| " + a + r" ([<≤]) \1 ∧ \1 ([<≤]) " + b + r"\}", body[len(prefix):])
    if not m or m[1] in (a, b):
        return None
    left = "[" if m[2] == "≤" else "("
    right = "]" if m[3] == "≤" else ")"
    if f"{left}{a},{b}{right}" in doc.replace(" ", ""):
        return left, right


def projection_symbol(name, entry, args, doc, declarations):
    """Distinguish an instance operation from a receiver's stored field."""
    position = entry.get("projection")
    if not position:
        return None
    leaf = name.rsplit(".", 1)[-1]
    # A named field abbreviated by a letter and a qualifier. Require a
    # checked projection equation and a mention of the field in its doc.
    if len(args) == 1 and re.fullmatch(r"[a-z][A-Z][a-z]+", leaf):
        arg = args[0]["name"]
        eq = entry.get("equation") or {}
        if (eq.get("body") == f"{name} {arg} = {arg}.{position}"
                and re.search(r"\b" + leaf + r"\b", doc)):
            return leaf[0] + r"_{\mathrm{" + leaf[1:].lower() + "}}"
    if len(args) != 2 or args[0]["type"] != args[1]["type"] or not re.fullmatch("[a-z]{3,}", leaf):
        return None
    for binder in entry["signature"]["binders"]:
        if binder["kind"] != "class" or binder.get("explicit"):
            continue
        owner = declarations.get(binder["type"].partition(" ")[0], {})
        fields = owner.get("fields") or []
        if (owner.get("class") and len(fields) == 1 and position == 1
                and fields[0].get("projectionName") == name
                and doc.lower().startswith(leaf) and re.search(r"\b" + leaf + r"\b", owner.get("doc") or "")):
            return r"\mathrm{" + leaf[0] + "}"


def structure_description(entry, args, doc, spelling):
    """Use a documented alias, or a noun phrase tied to the class parameters."""
    if not entry.get("class") or not args:
        return None
    if entry.get("laws") and len(args) == 1:
        alias = re.match(r"An? [\w -]+, also known as (?:a|an) ([A-Za-z -]+), is ", doc)
        if alias:
            return alias[1]
        noun = re.match(r"An? ([a-z -]+) \(([a-z]+)\) ([a-z -]+) is ", doc)
        if noun:
            return " ".join(noun.groups())
    # A class of objects parametrized by a carrier and a base. The
    # description must mention both checked parameters in that order.
    if spelling.endswith(" class") and len(args) == 2:
        noun = spelling.removesuffix(" class")
        mentions = re.findall(r"\x60([^\x60]+)\x60", doc)
        if (len(mentions) >= 2 and mentions[0].endswith(" : " + args[0]["name"])
                and mentions[1] == args[1]["name"] and re.search(r"\b" + noun + r"s?\b", doc)):
            return noun + " family"


def readings(declarations, words):
    """Return interval frames, short symbols and unambiguous descriptive names."""
    frames, symbols, labels = {}, {}, {}
    for name, e in declarations.items():
        sig = e.get("signature")
        doc = " ".join((e.get("doc") or "").strip().split("\n\n", 1)[0].split())
        if not sig or not doc or e.get("eliminationRule") or e.get("display", name) != name:
            continue
        args = [b for b in sig["binders"] if b.get("explicit")]
        if frame := interval_frame(name, e, args, doc):
            frames[name] = frame
        if symbol := projection_symbol(name, e, args, doc, declarations):
            symbols[name] = symbol
        if (not args and sig.get("typeResult") and e.get("equation")
                and (m := re.search(r"\bdenoted ([\[(])(\d+), ∞([\])])(?=[., ]|$)", doc))):
            symbols[name] = m[1] + m[2] + r",\infty" + m[3]
        leaf = name.rsplit(".", 1)[-1]
        spelling = words(leaf)
        if not spelling:
            continue
        label = structure_description(e, args, doc, spelling)
        if sig["body"] == "Prop":
            # A definition of the form "A ... is ... if ..." describes
            # the predicate after the verb, not the generic subject.
            m = re.match(r"A ([a-z -]+?) is ([a-z -]+?) up to \x60(\w+)\x60 if ", doc)
            if m and any(b["name"] == m[3] for b in args):
                label = m[2]
            if len(args) == 1:
                var = re.escape(args[0]["name"])
                m = re.match(r"A ([a-z -]+) \x60" + var + r"\x60(?: between [a-z -]+)? is (?:called )?([a-z -]+?) if ", doc)
                if m:
                    label = m[2] + " " + m[1]
                elif doc.startswith("\x60" + leaf + " " + args[0]["name"] + "\x60 means "):
                    label = spelling
        # The noun after "of" must select one checked input. Other
        # operands stay in declaration order, including function arguments.
        if m := re.match(r"The ([a-z -]+) of (?:a|an) ([a-z -]+)\.", doc):
            carriers = [b["type"].partition(" ")[0] for b in args]
            matches = [c for c in carriers if words(c.rsplit(".", 1)[-1]) == m[2]]
            if len(matches) == 1 and (len(args) == 1 or (
                    matches[0] in declarations and name in (e.get("equation") or {}).get("dependencies", ()))):
                label = m[1]
        if len(args) == 2 and args[0]["type"] == args[1]["type"]:
            m = re.fullmatch(r"The ([A-Za-z-]+(?: [a-z-]+){1,4}) on [a-z -]+\.", doc)
            if m and m[1].lower().startswith(sig["body"].lower()):
                label = m[1]
        if not args and (m := re.match(r"The ([a-z -]+) on (?:a|an) [a-z]+ \x60", doc)):
            label = m[1]
        if m := re.fullmatch(r"The “([a-z -]+)” ([a-z]+) of [a-z -]+\.", doc):
            label = m[1] + " " + m[2]
        if sig["body"] == "Prop" and e.get("class") and len(args) == 1:
            if m := re.match(r"A class registering that (?:a|an) [a-z -]+ (admits [a-z -]+)\.", doc):
                label = m[1]
        if spelling.startswith("to ") and spelling[3:] in doc.lower():
            if words(sig["body"].partition(" ")[0].rsplit(".", 1)[-1]) == spelling[3:]:
                label = "as " + spelling[3:]
        # A documented application (including receiver syntax) ties a
        # readable author spelling to the actual checked declaration.
        if not label and len(spelling) >= 5 and not re.search(r"\b[a-z]\b|[0-9]", spelling):
            if re.search(r"(?:\x60|\.)" + re.escape(leaf) + r"(?: |\x60)", doc) and (
                    e.get("equation") or e.get("fields") or e.get("laws")):
                label = spelling
            elif len(spelling.split()) >= 2 and re.search(r"\b" + spelling + r"\b", doc.lower()):
                label = spelling
        if label and not label.endswith(" class") and re.fullmatch(r"[A-Za-z][A-Za-z -]{2,45}", label):
            labels[name] = label
    counts = Counter(symbols.values())
    return frames, {k: s for k, s in symbols.items() if counts[s] == 1}, labels
