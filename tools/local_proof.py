"""Check availability and closure of facts in manuscript proof blocks."""

from dataclasses import dataclass


@dataclass(frozen=True)
class ProofBlock:
    conclusion: str
    steps: tuple


def split_proposition(formula, operator):
    """Read a binary connective in the extractor's parenthesized formulas."""
    if not formula.startswith("(") or not formula.endswith(")"):
        return None
    depth = 0
    for i, token in enumerate(formula[1:-1], 1):
        if depth == 0 and formula.startswith(operator, i):
            return formula[1:i], formula[i + len(operator):-1]
        depth += (token in "([{⟨") - (token in ")]}⟩")
    return None


def step_premises(step):
    kind, _, premises, *_ = step
    if kind == "application":
        return tuple(value for role, value in step[3] if role == "premise")
    return (premises,) if kind in {"conversion", "contradiction"} else premises


def check_block(target, steps, assumptions=(), *, compare=lambda formula: formula, evidence=None):
    """Require earlier evidence and return only the block's declared conclusion."""
    _check_block(target, steps, assumptions, compare, {}, {}, "root", evidence)
    return target


def _check_block(target, steps, assumptions, compare, inherited, inherited_facts, scope, evidence):
    known = inherited.copy()
    local = {f"{scope}/a{i}": formula for i, formula in enumerate(assumptions, 1)}
    known.update((compare(formula), ref) for ref, formula in local.items())
    facts = {**inherited_facts, **local}
    if evidence is not None:
        scopes, entries = evidence
        block = {"id": scope, "goal": target, "assumptions": local, "steps": []}
        scopes.append(block)

    def require(formula, reference=None, binding=None):
        expected = compare(formula)
        ref = reference or known.get(expected)
        if ref is None or reference is not None and (ref not in facts or compare(facts[ref]) != expected):
            raise ValueError(f"premise not established in this proof block: {formula}")
        if evidence is not None:
            premise = {"formula": formula, "establishedBy": ref}
            if binding is not None:
                premise["sourceBinding"] = binding
            entry["premises"].append(premise)

    def nested(goal, deductions, local):
        branch = f"{identifier}/b{len(children) + 1}"
        children.append(branch)
        _check_block(goal, deductions, local, compare, known, facts, branch, evidence)

    for index, step in enumerate(steps, 1):
        core = step[3] if step[0] == "uses_data" else step
        kind, result, *detail = core
        identifier = f"{scope}/s{index}"
        children = []
        if evidence is not None:
            entry = {"id": identifier, "kind": kind, "conclusions": [result],
                     "premises": [], "branches": children}
            block["steps"].append(entry)
            entries[id(step)] = entry
        if core is not step:
            for formula, reference, binding in step[2]:
                require(formula, reference, binding)
        if kind == "define":
            if evidence is not None:
                entry["conclusions"] = []
                entry["definition"] = {"name": result, "value": detail[0]}
            continue
        if kind in {"application", "infer", "conversion", "contradiction"}:
            for premise in step_premises(core):
                require(premise)
        elif kind == "stated_law":
            structures, premises = detail
            for structure in structures:
                require(*structure)
            for premise in premises:
                require(premise)
        elif kind == "property":
            if evidence is not None:
                entry["object"] = detail[0]
        elif kind in {"subproof", "data_subproof"}:
            binders, conclusion, body = detail
            nested(conclusion, body, [b["type"] for b in binders
                                      if b["kind"] == "hyp" and (kind == "subproof" or b.get("value") is None)])
        elif kind == "equivalence":
            required, directions = detail
            sides = split_proposition(result, " <=> ")
            if not sides or len(required) != 2 or len(directions) != 2:
                raise ValueError("equivalence requires both directions")
            left, right = sides
            implications = (f"({left} => {right})", f"({right} => {left})")
            if tuple(map(compare, required)) != tuple(map(compare, implications)):
                raise ValueError(f"directions do not match the equivalence: {result}")
            for expected, direction in zip(required, directions):
                if compare(expected) != compare(direction.conclusion):
                    raise ValueError(f"equivalence direction does not establish: {expected}")
                nested(expected, direction.steps, ())
        elif kind in {"natural", "elimination"}:
            _, _, cases, premises, coverage = detail
            if not cases or kind == "natural" and len(cases) != 2:
                raise ValueError("elimination requires all its proof blocks")
            if kind == "elimination" and tuple(map(compare, coverage)) != tuple(
                compare(case.conclusion) for case in cases
            ):
                raise ValueError("elimination branches do not match the checked premises")
            for premise in premises:
                require(premise)
            for case in cases:
                nested(case.conclusion, case.steps, ())
        elif kind == "conjuncts":
            parts, = detail
            require(result)
            known.update((compare(part), identifier) for part in parts)
            if evidence is not None:
                entry["conclusions"] = parts
            continue
        elif kind == "cases":
            split, branches = detail
            if split is not None:
                require(split)
            if len(branches) != 2:
                raise ValueError("case split requires both branches")
            for guard, branch in branches:
                nested(result, branch, (guard,))
        elif kind == "exists":
            premise, _, witness_property, body = detail
            require(premise)
            nested(result, body, (witness_property,))
        elif kind == "witness":
            _, _, witness_property = detail
            require(witness_property)
        else:
            raise ValueError(f"unsupported proof block step: {kind}")
        known[compare(result)] = identifier

    if compare(target) not in known:
        raise ValueError(f"proof block did not establish its conclusion: {target}")
    if evidence is not None:
        block["establishedBy"] = known[compare(target)]
