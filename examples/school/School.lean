import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic

namespace School

theorem evenSum (a b : ℕ) (ha : 2 ∣ a) (hb : 2 ∣ b) : 2 ∣ a + b := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  exact (Nat.mul_add 2 m n).symm

theorem differenceOfSquares {R : Type*} [CommRing R] (a b : R) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  calc
    (a + b) * (a - b) = a * (a - b) + b * (a - b) := by rw [add_mul]
    _ = (a * a - a * b) + (b * a - b * b) := by rw [mul_sub, mul_sub]
    _ = a ^ 2 - b ^ 2 := by ring

theorem fixedSumProduct {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a t : R) : (a + t) * (a - t) ≤ a ^ 2 ∧ (a + 0) * (a - 0) = a ^ 2 := by
  constructor
  · rw [differenceOfSquares]
    exact sub_le_self _ (sq_nonneg t)
  · ring

end School
