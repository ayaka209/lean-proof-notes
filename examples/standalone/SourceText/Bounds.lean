namespace Bounds

/-- A strict bound survives a weak upper bound. -/
theorem extend (a b c : Nat) (h : a < b) (k : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h k

theorem unused (n : Nat) : n ≤ n := Nat.le_refl n

end Bounds
