import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

namespace PairedProofs

-- Nat.gcd_add_self_right
theorem gcdByDivisibility (m n : ℕ) : Nat.gcd m (n + m) = Nat.gcd m n := by
  apply Nat.dvd_antisymm
  · have left : Nat.gcd m (n + m) ∣ m := Nat.gcd_dvd_left m (n + m)
    have right : Nat.gcd m (n + m) ∣ n + m := Nat.gcd_dvd_right m (n + m)
    have rest : Nat.gcd m (n + m) ∣ n := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub right left
    exact Nat.dvd_gcd left rest
  · have left : Nat.gcd m n ∣ m := Nat.gcd_dvd_left m n
    have right : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
    exact Nat.dvd_gcd left (Nat.dvd_add right left)

theorem gcdBySpecialization (m n : ℕ) : Nat.gcd m (n + m) = Nat.gcd m n := by
  simpa only [one_mul, mul_one] using Nat.gcd_add_mul_right_right m n 1

end PairedProofs
