"""Generate citation descriptions from a saved Lean reference inventory."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
from urllib.parse import quote

from type_names import documented_type_name
from semantic_notation import readings


def short_doc(doc):
    paragraph = (doc or "").strip().split("\n\n", 1)[0]
    text = " ".join(paragraph.replace("**", "").split())
    label = re.split(r"(?<=\.) (?=[A-Z])", text, maxsplit=1)[0].rstrip(".")
    if len(label) > 100 or re.search(r"[\x60\[\]{}\\$#<>*_]", label):
        return ""
    return label


def build_map(ir):
    citations = {}
    for name, entry in ir.get("referenceInfo", {}).items():
        citations[name] = {
            "label": short_doc(entry["doc"]),
            "body": entry["body"],
            "binders": entry["binders"],
            "expressionNodes": entry.get("expressionNodes", ()),
            "module": entry["module"],
            "source": entry.get("source"),
            "eliminationRule": entry.get("eliminationRule", False),
        }
    return citations


def source_note(entry):
    source = entry.get("source")
    if not source:
        return ""
    module, line = source["module"], source["line"]
    if not isinstance(line, int) or line < 1 or not re.fullmatch(r"(?:[^\W\d]\w*\.)*[^\W\d]\w*", module):
        return ""
    return f"Lean source · `{module}`, line {line}."


def documented_structures(binders, metadata):
    """Return documented wording keyed by the actual checked instance binders."""
    entries = {b["id"]: b["structure"] for b in binders if "structure" in b}
    names = {b.get("id"): b["name"] for b in binders}

    def definition(name):
        paragraph = (metadata.get(name, {}).get("doc") or "").strip().split("\n\n", 1)[0]
        plain = " ".join(paragraph.replace("`", "").split())
        match = re.match(r"^An? ([A-Za-z][A-Za-z -]*?) is (.+?)(?:\.\s|\.$|$)", plain)
        return (match[1].lower(), match[2]) if match else ("", "")

    def ancestors(name):
        pending = [name]
        visited = set()
        while pending:
            parent = pending.pop()
            if parent not in visited:
                visited.add(parent)
                pending.extend(metadata.get(parent, {}).get("parents", ()))
        return visited

    def order(name):
        noun, description = definition(name)
        if (noun.endswith(" order") and re.search(r"\brelation\b", description) and
                any(metadata.get(parent, {}).get("relation") for parent in ancestors(name))):
            return noun
        return None

    result = {}
    for identifier, instance in entries.items():
        carrier = instance["carrier"]
        inputs = instance["inputs"]
        if carrier not in names or identifier in result or len(inputs) != 2:
            continue
        source_ids = [edge["source"] for edge in inputs]
        if (len(set(source_ids)) != 2 or any(
                source not in entries or source in result or entries[source]["carrier"] != carrier
                or edge["class"] not in ancestors(entries[source]["class"])
                for source, edge in zip(source_ids, inputs))):
            continue
        ordering = [i for i, edge in enumerate(inputs) if order(edge["class"])]
        if len(ordering) != 1 or not metadata.get(instance["class"], {}).get("parents"):
            continue
        order_pos, = ordering
        algebra_pos = 1 - order_pos
        base_algebra, _ = definition(inputs[algebra_pos]["class"])
        base_order = order(inputs[order_pos]["class"])
        algebra, _ = definition(entries[source_ids[algebra_pos]]["class"])
        actual_order = order(entries[source_ids[order_pos]]["class"])
        _, description = definition(instance["class"])
        if not (base_algebra and algebra and actual_order):
            continue
        pattern = (rf"an? ([a-z -]*?){re.escape(base_algebra)} with an? {re.escape(base_order)} "
                   r"such that ([a-zA-Z ,'-]+)")
        if match := re.fullmatch(pattern, description):
            qualifier, compatibility = match.groups()
            adjective = re.fullmatch(r"([a-z]+(?:al|ar)) order", actual_order)
            title = f"{adjective[1]}ly ordered {algebra}" if adjective else f"{algebra} with a {actual_order}"
            wording = f"{qualifier}{title} such that {compatibility}"
            result[identifier] = (names[carrier], wording)
            result.update((source, None) for source in source_ids)

    for identifier, instance in entries.items():
        if identifier not in result and instance["carrier"] in names:
            if noun := order(instance["class"]):
                result[identifier] = (names[instance["carrier"]], f"set with a {noun}")
    return result


def documented_function_families(binders, declarations):
    """Read a family role from checked binder links and an explicit description."""
    names = {binder.get("id"): binder["name"] for binder in binders}
    candidates = [(binder, binder["functionFamily"]) for binder in binders if "functionFamily" in binder]
    result = {}
    for binder, family in candidates:
        carrier = family["carrier"]
        if carrier not in names or sum(other["carrier"] == carrier for _, other in candidates) != 1:
            continue
        if not family.get("injectivity") or not declarations.get(family["coercion"], {}).get("functionCoercion"):
            continue
        role = {**family, "witness": binder["id"], "noun": "functions"}
        descriptions = []
        for requirement in binders:
            evidence = requirement.get("familyProperty") or requirement.get("familyRole", {})
            if evidence.get("family") != binder["id"]:
                continue
            entry = declarations.get(evidence["declaration"], {})
            paragraph = " ".join((entry.get("doc") or "").strip().split("\n\n", 1)[0].split())
            statement = re.match(r"^`([^`]+)` (?:states|asserts) that `([^`]+)` is a type of ([A-Za-z ()-]+)\.(?:\s|$)",
                                 paragraph)
            if not statement or not statement[1].split():
                continue
            head, *parameters = statement[1].split()
            index = evidence["carrierArgument"]
            if (head not in {evidence["declaration"], entry.get("display"), evidence["declaration"].rsplit(".", 1)[-1]}
                    or index >= len(parameters) or statement[2] != parameters[index]):
                continue
            descriptions.append((requirement, statement[3]))
        if len(descriptions) == 1:
            requirement, noun = descriptions[0]
            role.update(noun=noun, property=requirement["id"], propertyType=" ".join(requirement["type"].split()))
        result[names[carrier]] = role
    return result


def source_words(spelling):
    """A plain label made from the author's declaration or field name."""
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*(?:_[A-Za-z][A-Za-z0-9]*)*", spelling) or len(spelling) < 2:
        return None
    words = re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", spelling)
    return words.replace("_", " ").lower()


def documented_roles(declarations, structures):
    """Read noun phrases from docs attached to checked declarations."""
    roles, refinements = {}, {}
    phrase = r"[A-Za-z][A-Za-z0-9 ,'-]{1,94}?"
    for name, entry in declarations.items():
        signature = entry.get("signature")
        if not signature or entry.get("eliminationRule") or not entry.get("doc"):
            continue
        intro = " ".join(entry["doc"].strip().split("\n\n", 1)[0].split())
        names = {name, entry.get("display", name), name.rsplit(".", 1)[-1]}
        is_type = signature.get("typeResult") or entry.get("class")
        role = documented_type_name(entry["doc"], name) if is_type else None
        kind = "structure"
        if not role and entry.get("class"):
            if match := re.match(rf"^Typeclass for ({phrase})(?:, namely\b|\.)", intro):
                role, kind = match[1], "property"
            elif match := re.match(rf"^A type `([^`]+)` is an? [“\"]({phrase})[”\"]", intro):
                if any(b["name"] == match[1] for b in signature["binders"]):
                    role = match[2]
            elif match := re.match(rf"^An? ({phrase})(?:\.|$)", intro):
                if not re.search(r"\b(?:is|are|has|that|which)\b", match[1]):
                    role = match[1]
            elif match := re.match(r"^([A-Za-z-]+) `([^`]+)`\.", intro):
                if match[2] in structures.get(name, {}).get("parents", ()):
                    refinements[name] = match[1].lower(), match[2]
        if not role and entry.get("projection") is not None:
            visible = [b for b in signature["binders"] if b.get("explicit")]
            if len(visible) == 1 and (match := re.match(rf"^The ({phrase}) of (?:an?|the) ", intro)):
                role, kind = match[1], "object"
        if not role and not is_type:
            if match := re.match(rf"^`([^`]+)` is (?:an?|the) ({phrase}) of type `([^`]+)`", intro):
                if match[1] in names and " ".join(signature["body"].split()) == match[3]:
                    role, kind = match[2], "object"
        if not role and is_type and (equation := entry.get("equation")):
            match = re.match(rf"^({phrase}) is `([A-Za-z]+)` for all elements of a type\.", intro)
            if match and match[2] in equation.get("dependencies", ()):
                role, kind = f"{match[2].lower()} {match[1].lower()}", "property"
        if role:
            roles[name] = role, kind if entry.get("class") or kind == "property" else "object"
    for name, (adjective, parent) in refinements.items():
        if parent in roles and roles[parent][1] == "structure":
            roles[name] = f"{adjective} {roles[parent][0]}", "structure"
    return roles


class SymbolBook:
    """Assign manuscript-local symbols from the checked declaration inventory."""

    def __init__(self, declarations, *, structures=None, published=None):
        self.declarations = declarations
        self.function_coercions = {name for name, entry in declarations.items() if entry.get("functionCoercion")}
        self.structures = structures or {}
        self.published = published
        self.used = {}
        self.named_structures = {}
        self.operation_shapes = {}
        self.checked_operations = set()
        self.locals = {}
        self.local_classes = {}
        self.function_families = {}
        self.projection_formulas = {}
        self.projection_terms = {}
        self.variables = {}
        self.variable_owners = {}
        self.short_names = {}
        names = {}
        for name, entry in declarations.items():
            printed = entry.get("display", name)
            parts = printed.split(".")
            for offset in range(0 if printed != name else 1, len(parts)):
                short = ".".join(parts[offset:])
                self.short_names[short] = name if short not in self.short_names else None
            source = entry.get("source")
            if (printed == name and source and not entry.get("eliminationRule")
                    and source["module"].split(".", 1)[0] not in {"Mathlib", "Init", "Std", "Lean"}
                    and (label := source_words(parts[-1]))):
                names[name] = label
        counts = Counter(names.values())
        self.source_names = {name: label for name, label in names.items() if counts[label] == 1}
        roles = documented_roles(declarations, self.structures)
        self.frames, self.symbols, labels = readings(declarations, source_words)
        for key, label in labels.items():
            if key not in roles or roles[key][0] in {"function", "set", "type"}:
                roles[key] = label, "property" if declarations[key]["signature"]["body"] == "Prop" else "object"
        counts = Counter(label for name, (label, _) in roles.items() if name not in self.source_names)
        counts.update(self.source_names.values())
        self.documented_roles = {name: role for name, role in roles.items() if counts[role[0]] == 1}
        self.descriptive = {name for name, label in labels.items()
                            if self.documented_roles.get(name, (None,))[0] == label}

    def lookup(self, printed):
        name = printed if printed in self.declarations else self.short_names.get(printed)
        return name, self.declarations.get(name)

    def marker(self, name, entry):
        if name in self.symbols:
            return self.used.setdefault(name, self.symbols[name])
        role = self.documented_roles.get(name)
        if label := self.source_names.get(name) or (role[0] if role else None):
            return self.used.setdefault(name, r"\operatorname{" + label.replace(" ", r"\,") + "}")
        family = r"\mathcal C" if entry["class"] else r"\mathsf f"
        return self.used.setdefault(name, family + "_{" + str(len(self.used) + 1) + "}")

    def definition_link(self, name, entry):
        module = entry.get("module") or self.structures.get(name, {}).get("module")
        if not module or module.split(".", 1)[0] not in {"Mathlib", "Init", "Std", "Lean"}:
            return None
        if entry.get("display", name) != name:
            return None
        page = quote(module.replace(".", "/"), safe="/")
        return f"https://leanprover-community.github.io/mathlib4_docs/{page}.html#{quote(name)}"

    def variable(self, name, preferred):
        if name in self.variables:
            return self.variables[name]
        while preferred in self.variable_owners:
            preferred = "{" + preferred + r"}^{\prime}"
        self.variables[name] = preferred
        self.variable_owners[preferred] = name
        return preferred


class ReferenceBook:
    def __init__(self, mapping, signatures, structured=(), *, published=None):
        self.mapping = mapping
        self.signatures = signatures
        self.structured = set(structured)
        self.used = {}
        self.published = {} if published is None else published
        self.construction_labels = {}
        self.calculation_only = set()
        self.calculation_groups = {}
        self.standalone = set()

    def marker(self, name, *, calculation=False):
        if calculation:
            self.calculation_only.add(name)
        else:
            self.standalone.add(name)
        if name not in self.mapping and name not in self.signatures:
            return None
        if name not in self.used:
            number = len(self.published) + len(self.used.keys() - self.published.keys()) + 1
            self.used[name] = self.published.get(name, f"L{number}")
        return self.used[name]

    def entries(self):
        for name, marker in self.used.items():
            if name in self.published:
                continue
            entry = self.mapping.get(name)
            if entry is None:
                entry = {"label": "", "body": self.signatures[name], "binders": [], "module": None}
            if name in self.structured:
                entry = {**entry, "eliminationRule": True}
            yield marker, entry


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path)
    parser.add_argument("--symbols", action="store_true", help="write the mathematical symbol inventory")
    options = parser.parse_args()
    ir = json.loads(options.ir.read_bytes())
    result = ir.get("notationInfo", {}) if options.symbols else build_map(ir)
    print(json.dumps(result, ensure_ascii=False, indent=2))
