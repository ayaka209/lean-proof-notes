"""Mathematical presentation of checked operator applications."""

import json
import re
import unicodedata


# These are complete mathematical glyphs, not aliases for Lean declarations.
_INFIX_GLYPHS = {"∆": r"\triangle", "△": r"\triangle", "\\": r"\setminus"}
_DELIMITERS = {"‖": (r"\lVert", r"\rVert"), "∥": (r"\lVert", r"\rVert")}
_STYLE_ARITY = {"infix": 2, "superscript": 1, "prefix": None, "function": None}
_SYMBOL = re.compile(r"(?:\\[A-Za-z]+|[A-Za-z+\-*/])")


def load_operator_layouts(path):
    try:
        entries = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"could not read operator layouts from {path}: {exc}") from exc
    if not isinstance(entries, dict):
        raise ValueError(f"{path}: operator layouts must be a JSON object")
    layouts = {}
    for declaration, entry in entries.items():
        if isinstance(entry, dict) and entry.keys() == {"style", "arity", "symbol"}:
            style, arity, symbol = (entry[key] for key in ("style", "arity", "symbol"))
            if (declaration.strip() and isinstance(style, str) and style in _STYLE_ARITY
                    and type(arity) is int and arity > 0 and _STYLE_ARITY[style] in (None, arity)
                    and isinstance(symbol, str) and _SYMBOL.fullmatch(symbol)):
                layouts[declaration] = style, arity, symbol
                continue
        raise ValueError(f"{path}: invalid operator layout for {declaration!r}")
    return layouts


def checked_layout(frame):
    """Recognize standard visual forms in a complete Lean-checked frame."""
    if len(frame) == 3 and not frame[0] and not frame[2] and frame[1] in _INFIX_GLYPHS:
        return "infix", _INFIX_GLYPHS[frame[1]]
    if len(frame) == 3 and not frame[0] and not frame[2] and len(frame[1]) == 1:
        glyph = frame[1]
        if not glyph.isascii() and unicodedata.category(glyph) == "Sm":
            return "infix", glyph
    if len(frame) == 2:
        left, right = frame
        if left == right and left in _DELIMITERS:
            return "delimiters", _DELIMITERS[left]
        if not left and len(right) == 1 and unicodedata.name(right, "").startswith("MODIFIER LETTER CAPITAL "):
            return "superscript", unicodedata.normalize("NFKC", right)
    return None


# Translate mathematical glyphs, independently of the declaration that
# introduced the notation. Never pass macro text through as TeX.
_BINDER_SIGNS = {"∀": r"\forall", "∃": r"\exists", "∄": r"\nexists",
                 "∫": r"\int", "∮": r"\oint", "∑": r"\sum", "∏": r"\prod",
                 "⋃": r"\bigcup", "⋂": r"\bigcap", "⋆": r"\star"}


def binder_symbol(marker):
    if not marker:
        return None
    base = _BINDER_SIGNS.get(marker[0])
    if not base and unicodedata.category(marker[0]) == "Sm" and not marker[0].isascii():
        base = marker[0]
    if not base:
        return None
    suffix = marker[1:]
    if not suffix or suffix == "!":
        return base + suffix
    if not all(unicodedata.decomposition(c).startswith("<super>") for c in suffix):
        return None
    script = unicodedata.normalize("NFKC", suffix).replace("−", "-")
    if re.fullmatch(r"[A-Za-z0-9+-]+", script):
        return base + r"^{\mathrm{" + script + "}}"
    return None
