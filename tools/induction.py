"""Check and replay the deductions shown in an ordinary natural-number induction."""

from graph_proof import body_deductions
from proof_certificate import can_replay, certificate_header, checked_branch, replay_lines

def project_induction(row, fold_simp):
    graph = row.get("premiseGraph", {})
    if not graph.get("checksDefeq"):
        return None
    plan = body_deductions(graph, fold_simp, natural_induction=True)
    if plan is None:
        return None
    _, _, base, successor = plan
    if not can_replay(base[-1]) or not can_replay(successor[-1]):
        return None
    return plan


def checked_induction(plan):
    _, _, (base_target, base), (_, hypothesis, step_target, step) = plan
    return (checked_branch(base_target, base),
            checked_branch(step_target, step, [(hypothesis, "induction_hypothesis")]))


def certificate(plan, imports):
    (base, base_proof), (step, step_proof) = checked_induction(plan)
    index, goal, (base_target, _), (variable, hypothesis, target, _) = plan
    lines = [*certificate_header(imports), "namespace ProofReaderInductionCertificate", "",
             f"private theorem base : {base_target} := by"]
    lines.extend(replay_lines(base, base_proof))
    lines += ["", f"private theorem successor ({variable} : Nat) (induction_hypothesis : {hypothesis}) : {target} := by"]
    lines.extend(replay_lines(step, step_proof))
    lines += ["", f"theorem replay ({index} : Nat) : {goal} :=",
              f"  Nat.rec (motive := fun ({index} : Nat) => {goal}) base successor {index}",
              "", "end ProofReaderInductionCertificate", ""]
    return "\n".join(lines)
