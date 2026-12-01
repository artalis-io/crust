import Std

namespace CRust.SearchPrefix

/-- A loop head continuing past both early exits represents a positive needle. -/
structure Iteration (max hay needle index : Nat) : Prop where
  positive : 0 < needle
  fits : needle ≤ hay
  native : hay ≤ max
  continues : index ≤ hay - needle

theorem compared_range (h : Iteration maxBytes hay needle index) :
    index + needle ≤ hay ∧ index < hay := by
  rcases h with ⟨hp,hfit,_,hindex⟩
  omega

theorem progress (h : Iteration maxBytes hay needle index) :
    index + 1 ≤ maxBytes ∧ maxBytes - (index + 1) < maxBytes - index := by
  have hb := (compared_range h).2
  have hm := h.native
  omega

/-- Common backing identity is a separate C-level precondition for subtraction. -/
theorem representable_match (h : Iteration maxBytes hay needle index) (bound : hay ≤ ptrdiffMax) :
    index ≤ ptrdiffMax ∧ index + needle ≤ maxBytes := by
  have hb := (compared_range h).1
  have hm := h.native
  omega

theorem guarded_count {cap maxBytes length part : Nat} (capBound : cap ≤ maxBytes) (lenFits : length ≤ cap)
    (passedGuard : part ≤ cap - length) : part + length ≤ maxBytes := by omega

end CRust.SearchPrefix
