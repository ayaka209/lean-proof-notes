"""Regression controls for sharing checked proofs."""
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from proof_optimization import shared_closed_facts


def check_closed_reuse():
    nodes, steps, origins = {}, {}, {}
    for i in ("a", "b"):
        nodes[i] = dict(proofIdentity=i, freeBindings=[], result="P", resultExpression=0)
        steps[i] = dict(id=i, premises=[], conclusions=["P"])
        origins[i] = (("application", "P", "Example.rule", ()), (i,))
    steps["end"] = dict(id="end", premises=[{"establishedBy": i} for i in ("a", "b")])
    origins["end"] = (("infer", "R", ("P",), (), "By calculation"), ("end",))
    source = SimpleNamespace(nodes=nodes, results=[[], []])

    def plan(numbers=None):
        return shared_closed_facts(source, [{"establishedBy": "end"}], steps, origins, numbers or {})

    assert not plan()[2]  # Same proposition, distinct proofs.
    nodes["b"]["proofIdentity"] = "a"
    assert plan()[1] == {"a": "a", "b": "a"}
    saved = steps["end"]["premises"]
    steps["end"]["premises"] = []
    assert plan()[1] == {"a": "a", "b": "a"}
    steps["end"]["premises"] = saved
    nodes["b"]["proofIdentity"] = None
    assert not plan()[2]
    nodes["b"]["proofIdentity"] = "a"
    assert not plan({"Example.rule": 1})[2]
    nodes["b"]["resultExpression"] = 1
    assert not plan()[2]  # Same printed formula, different checked proposition.
    nodes["b"].update(resultExpression=0, freeBindings=["local"])
    assert not plan()[2]
    nodes["b"]["freeBindings"] = []
    source.results[0] = [{"binding": "local"}]
    assert not plan()[2]
    source.results[0] = []
    steps["b"]["premises"] = [{"establishedBy": "branch/a1"}]
    assert not plan()[2]


check_closed_reuse()
