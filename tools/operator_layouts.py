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
    if len(frame) == 2:
        left, right = frame
        if left == right and left in _DELIMITERS:
            return "delimiters", _DELIMITERS[left]
        if not left and len(right) == 1 and unicodedata.name(right, "").startswith("MODIFIER LETTER CAPITAL "):
            return "superscript", unicodedata.normalize("NFKC", right)
    return None
