namespace Limits

theorem stronger (n : Nat) (P : Nat → Prop)
    (step : ∀ k, (∀ m, m < k → P m) → P k) : P n :=
  Nat.strongRecOn n step

end Limits
