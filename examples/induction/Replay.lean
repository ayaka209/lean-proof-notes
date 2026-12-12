import Lean
import Init
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option linter.all false

open Lean Meta Elab Tactic in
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

namespace ProofReaderInductionCertificate

private theorem base : Nat.zero < 2 ^ Nat.zero := by
  have premise_1 : 0 < Nat.succ 0 := by
    exact @_root_.Nat.zero_lt_succ (0)
  have premise_2 : Nat.zero < 2 ^ Nat.zero := by
    exact premise_1
  exact premise_2

private theorem successor (k : Nat) (induction_hypothesis : k < 2 ^ k) : Nat.succ k < 2 ^ Nat.succ k := by
  have premise_1 : Nat.succ k ≤ 2 ^ k := by
    exact induction_hypothesis
  have premise_2 : 0 < 2 ^ k := by
    check_arguments
      exact @_root_.Nat.zero_lt_of_lt (k) (2 ^ k) induction_hypothesis
  have premise_3 : 2 ^ k < 2 ^ k + 2 ^ k := by
    check_arguments
      exact @_root_.Nat.lt_add_of_pos_right (2 ^ k) (2 ^ k) premise_2
  have premise_4 : Nat.succ k < 2 ^ k + 2 ^ k := by
    check_arguments
      exact @_root_.Nat.lt_of_le_of_lt (Nat.succ k) (2 ^ k) (2 ^ k + 2 ^ k) premise_1 premise_3
  have premise_5 : Nat.succ k < 2 ^ Nat.succ k := by
    simpa only [_root_.Nat.two_pow_succ] using premise_4
  exact premise_5

theorem replay (n : Nat) : n < 2 ^ n :=
  Nat.rec (motive := fun (n : Nat) => n < 2 ^ n) base successor n

end ProofReaderInductionCertificate
