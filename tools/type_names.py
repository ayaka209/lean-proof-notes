"""Read mathematical type names from declaration docs and user extensions."""

import json
import re


_NOUN_PHRASE = r"((?:\([A-Za-z]+\) )?[A-Za-z][A-Za-z0-9 -]{1,48}?)"
_TYPE_DESCRIPTIONS = (
    # Definition sentences introduce the mathematical name before the verb.
    re.compile(rf"^(?:An?|The) {_NOUN_PHRASE} (?:is|are)\b", re.IGNORECASE),
    # Some docstrings introduce the name directly, followed by its operands.
    re.compile(rf"^(?:(?:An?|The) )?{_NOUN_PHRASE} between\b", re.IGNORECASE),
    re.compile(rf"^Bundled {_NOUN_PHRASE}(?=\.|$)", re.IGNORECASE),
)
_COLLECTION_DESCRIPTION = re.compile(
    rf"^`([^`]+)` is the (?:type|set|space|family) of {_NOUN_PHRASE}"
    r"(?= (?:with|whose|indexed by|on|over)\b|[.,;]|$)", re.IGNORECASE)
_TEX_SYNTAX = re.compile(r"[\\{}$%#&_^~]")


def documented_type_name(doc, declaration=None):
    """Use the leading description of a checked Lean declaration."""
    # Inspect only the opening paragraph. Examples, aliases and other details
    # later in the docstring can describe types other than this declaration.
    lead = " ".join((doc or "").strip().split("\n\n", 1)[0].split())
    lead = re.sub(r" \((?:aka,|also called) [^()]+\)", "", lead, flags=re.IGNORECASE)
    if declaration and (match := _COLLECTION_DESCRIPTION.match(lead)):
        head = match[1].split()[0]
        if head in (declaration, declaration.rsplit(".", 1)[-1]):
            return match[2]
    # Relative clauses describe the property, not a noun ending in
    # "which". Accept only plain wording with optional numeric literals.
    if match := re.fullmatch(r"A type ?class for [a-zA-Z -]+ (?:which|that) are "
                             r"([a-zA-Z -]+(?: \x60[0-9]+\x60)?)\.", lead, re.I):
        return match[1].replace("\x60", "")
    for pattern in _TYPE_DESCRIPTIONS:
        if match := pattern.match(lead):
            label = match[1].strip()
            if not re.search(r"\b(?:is|are|which|that|whose)\b", label, re.IGNORECASE):
                return label
    # A formal signature or an unfamiliar sentence leaves the name unresolved.
    return None


def load_type_names(path):
    """Load plain-text labels keyed by canonical Lean declaration names."""
    try:
        entries = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"could not read type names from {path}: {exc}") from exc
    if not isinstance(entries, dict):
        raise ValueError(f"{path}: type names must be a JSON object")
    names = {}
    for declaration, value in entries.items():
        label = " ".join(value.split()) if isinstance(value, str) else ""
        if not declaration.strip() or not label or _TEX_SYNTAX.search(label):
            raise ValueError(f"{path}: expected a nonempty plain-text type name for {declaration!r}")
        names[declaration] = label
    return names


def type_names_from_docs(docs, overrides=None):
    names = {declaration: label for declaration, doc in docs.items()
             if (label := documented_type_name(doc, declaration))}
    names.update(overrides or {})
    return names
