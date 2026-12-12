namespace SourceText

/-- `Payload α` is the type of payloads with one stored value. -/
structure Payload (α : Type) where
  value : α

/-- Two successive equalities give equality of the endpoints. The proof uses `Eq.trans`. -/
theorem endpoints {α : Type} (a b c : α) (hab : a = b) (hbc : b = c) : a = c :=
  Eq.trans hab hbc

end SourceText
