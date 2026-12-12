import SourceText.Bounds

namespace Chain

theorem extend (a b c d : Nat) (h : a < b) (k : b ≤ c) (l : c ≤ d) : a < d :=
  Bounds.extend a c d (Bounds.extend a b c h k) l

end Chain
