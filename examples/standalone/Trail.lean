import SourceText.Chain
import SourceText.Basic

namespace Trail

theorem compare (a b c d : Nat) (h : a < b) (k : b ≤ c) (l : c ≤ d) : a ≠ d :=
  Nat.ne_of_lt (Chain.extend a b c d h k l)

theorem endpoints (x y z : Nat) (p : x = y) (q : y = z) : x = z :=
  SourceText.endpoints x y z p q

theorem byCases (a b c : Nat) (h : a < b ∨ a < c) (k : b ≤ c) : a < c :=
  Or.elim h (fun left => Bounds.extend a b c left k) (fun right => right)

theorem result (a b c d : Nat) (h : a < b) (k : b ≤ c) (l : c ≤ d) : a ≠ d :=
  compare a b c d h k l

end Trail
