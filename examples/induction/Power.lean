import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

namespace PairedProofs

-- Nat.lt_two_pow_self
theorem powerTactic (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have positive : 0 < 2 ^ n := Nat.zero_lt_of_lt ih
      calc
        n + 1 ≤ 2 ^ n := ih
        _ < 2 ^ n + 2 ^ n := Nat.lt_add_of_pos_right positive
        _ = 2 ^ (n + 1) := (Nat.two_pow_succ n).symm

theorem powerTerm (n : ℕ) : n < 2 ^ n :=
  Nat.rec (motive := fun k => k < 2 ^ k) (Nat.zero_lt_succ 0)
    (fun k ih => by
      rw [Nat.two_pow_succ]
      exact Nat.lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt ih))) n

end PairedProofs
