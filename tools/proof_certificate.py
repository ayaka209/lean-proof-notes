"""Replay a scoped manuscript deduction in Lean."""

from local_proof import check_block, split_proposition, step_premises


_SUPPORTED = {
    "By the cited result", "By transitivity", "By substitution",
    "By rewriting", "By simplification", "By reflexivity", "By unfolding the definition",
}

_CHECK_ARGUMENTS = """open Lean Meta Elab Tactic in
elab "check_arguments" proof:tacticSeq : tactic => do
  let goal ← getMainGoal
  evalTactic proof
  goal.withContext do
    let term := (← instantiateMVars (mkMVar goal)).consumeMData
    unless term.isApp do throwError "expected a rule application"
    let mut signature ← inferType term.getAppFn
    for argument in term.getAppArgs do
      let .forallE _ expected body _ ← whnf signature | throwError "expected a rule premise"
      if ← isProp expected then
        let actual ← inferType argument
        unless (← Core.betaReduce actual) == (← Core.betaReduce expected) do
          let displayedActual ← ppExpr actual
          let displayedExpected ← ppExpr expected
          unless displayedActual.pretty == displayedExpected.pretty do
            throwError "explicit conversion missing: supplied {actual}, required {expected}"
      signature := body.instantiate1 argument
"""


def can_replay(steps):
    return all(step[0] in {"application", "conversion"} or (step[0] == "infer" and step[-1] in _SUPPORTED)
               for step in steps)


def checked_branch(target, deductions, hypotheses=()):
    if not can_replay(deductions):
        raise ValueError("this proof block contains a deduction outside the Lean replay fragment")
    known = dict(hypotheses)
    check_block(target, deductions, known)
    lines = []
    for step in deductions:
        kind, result, _, *reason = step
        if result in known:
            continue
        if kind == "application":
            proof = replay_application(step, known)
        else:
            if kind == "conversion":
                reason = [(), "By unfolding the definition"]
            rules, method = reason
            proof = justification([known[fact] for fact in step_premises(step)], rules, method)
        lines.append((result, proof))
        known[result] = f"premise_{len(lines)}"
    return lines, known[target]


def replay_application(step, known):
    _, _, rule, instantiation = step
    terms = []
    for role, value in instantiation:
        if role == "premise":
            terms.append(known[value])
        elif role == "instance":
            terms.append("(inferInstance)")
        else:
            terms.append("(" + lean_proposition(value) + ")")
    proof = "exact " + " ".join(["@_root_." + rule, *terms])
    return "check_arguments\n  " + proof if step_premises(step) else proof


def justification(names, rules, method):
    if method == "By unfolding the definition":
        premise, = names
        return "exact " + premise
    if method == "By reflexivity":
        return "rfl"
    if method == "By transitivity":
        return "check_arguments\n  exact Trans.trans " + " ".join(names)
    if method == "By the cited result":
        rule, = rules
        if not names:
            return f"first | exact _root_.{rule} | apply _root_.{rule}"
        choice = " | ".join("exact " + name for name in names)
        return "\n".join(["check_arguments", "  apply _root_." + rule, "  all_goals first | " + choice])
    if method == "By substitution":
        source, *equations = names
        if len(equations) == 1 and not rules:
            equation, = equations
            return f"first | exact Eq.mp {equation} {source} | exact Eq.mpr {equation} {source}"
        rewrites = ", ".join([*equations, *("_root_." + rule for rule in rules)])
        return f"simpa only [{rewrites}] using {source}"
    rewrites = ", ".join([*names, *("_root_." + rule for rule in rules)])
    return f"simp only [{rewrites}]"


def certificate_header(imports):
    return [*(f"import {module}" for module in dict.fromkeys(["Lean", *imports])), "",
            "set_option autoImplicit false", "set_option warningAsError true",
             "set_option linter.all false", "",
            _CHECK_ARGUMENTS]


def lean_proposition(formula):
    for operator, lean in ((" <=> ", " ↔ "), (" => ", " → "), (" ∨ ", " ∨ "), (" ∧ ", " ∧ ")):
        if parts := split_proposition(formula, operator):
            left, right = map(lean_proposition, parts)
            return f"({left}{lean}{right})"
    if formula.startswith("(¬ "):
        return "(¬ " + lean_proposition(formula[3:-1]) + ")"
    return formula


def replay_lines(deductions, proof):
    lines = []
    for position, (result, command) in enumerate(deductions, 1):
        lines.append(f"  have premise_{position} : {lean_proposition(result)} := by")
        lines.extend("    " + line for line in command.splitlines())
    return [*lines, f"  exact {proof}"]


def local_theorem(name, parameters, target, deductions, hypotheses):
    lines, proof = checked_branch(target, deductions, hypotheses)
    binders = " ".join(f"({name} : {formula})" for name, formula in parameters)
    local = " ".join(f"({name} : {lean_proposition(formula)})" for formula, name in hypotheses)
    return [f"theorem {name} {binders} {local} : {lean_proposition(target)} := by", *replay_lines(lines, proof), ""]


def equivalence_theorem(name, parameters, step, hypotheses=()):
    kind, target, _, directions = step
    if kind != "equivalence":
        raise ValueError("expected an equivalence proof")
    check_block(target, (step,), (formula for formula, _ in hypotheses))
    binders = [f"({name} : {ty})" for name, ty in parameters]
    binders.extend(f"({name} : {lean_proposition(formula)})" for formula, name in hypotheses)
    lines = [f"theorem {name} {' '.join(binders)} : {lean_proposition(target)} := by"]
    for i, direction in enumerate(directions, 1):
        lines.append(f"  have direction_{i} : {lean_proposition(direction.conclusion)} := by")
        local = hypotheses
        destination, deductions = direction.conclusion, direction.steps
        if len(deductions) == 1 and deductions[0][0] == "subproof":
            _, _, binders, destination, deductions = deductions[0]
            if len(binders) != 1 or binders[0]["kind"] != "hyp":
                raise ValueError("expected one introduced hypothesis in the direction")
            lines.append("    intro direction_hypothesis")
            local = (*hypotheses, (binders[0]["type"], "direction_hypothesis"))
        replay = checked_branch(destination, deductions, local)
        lines.extend("  " + line for line in replay_lines(*replay))
    return [*lines, "  exact Iff.intro direction_1 direction_2", ""]
