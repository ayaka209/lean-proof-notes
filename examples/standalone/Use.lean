import SourceText.Basic

namespace SourceText

/-- Successive equalities of payloads give equality of the endpoints. -/
theorem payload_endpoints {α : Type} (p q r : Payload α) (hpq : p = q) (hqr : q = r) : p = r :=
  endpoints p q r hpq hqr

end SourceText
