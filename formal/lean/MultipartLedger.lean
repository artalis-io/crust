import Std

namespace CRust.MultipartLedger

/-- B counts published parts, P counts published bytes of this part, H denotes
initialized header bytes, L counts unconsumed input, and D denotes its published
prefix. All ghost counts are interpreted at public exits and parser loop heads. -/
structure Counts where
  B : Nat
  P : Nat
  H : Nat
  L : Nat
  D : Nat
  T : Nat

def Valid (m : Nat) (s : Counts) : Prop :=
  s.D ≤ s.L ∧ s.L ≤ s.T ∧ s.B + s.P + s.H + (s.L - s.D) ≤ s.T ∧ s.T ≤ m

inductive Edge (m : Nat) : Counts → Counts → Prop where
  | frame : Edge m s s
  | append (room : s.T + n ≤ m) : Edge m s {s with L := s.L+n, T := s.T+n}
  | apply : Edge m s {s with L := s.L-s.D, D := 0}
  | consume (head : s.D=0) (fit : n ≤ s.L) : Edge m s {s with L := s.L-n}
  | reset (head : s.D=0) (fit : 2 ≤ s.L) : Edge m s {s with P:=0,H:=0,L:=s.L-2}
  | accumulate (head : s.D=0) (fit : n ≤ s.L) :
      Edge m s {s with H:=s.H+n,L:=s.L-n}
  | beginPart (head : s.D=0) (paid : 0<s.H) :
      Edge m s {s with B:=s.B+1,H:=0}
  | publish (head : s.D=0) (fit : n ≤ s.L) :
      Edge m s {s with P:=s.P+n,D:=n}

theorem initial : Valid m ⟨0,0,0,0,0,0⟩ := by simp [Valid]

theorem edge_preserves (h : Valid m s) (step : Edge m s t) : Valid m t := by
  obtain ⟨hd,hl,hpaid,hm⟩ := h
  cases step <;> simp only [Valid] <;> omega

inductive History (m : Nat) : Counts → Counts → Prop where
  | refl : History m s s
  | snoc : History m s t → Edge m t u → History m s u

theorem history_preserves (h : Valid m s) (steps : History m s t) : Valid m t := by
  induction steps with
  | refl => exact h
  | snoc _ edge ih => exact edge_preserves ih edge

theorem unlimited_publication_fits (h : Valid m s) (head : s.D=0) (nfits : n ≤ s.L) :
    s.P + n ≤ m := by
  obtain ⟨_,_,paid,bound⟩ := h
  omega

theorem signed_part_fits_from_total (h : Valid m s) (paid : 0<s.H) (bound : s.T ≤ intMax) :
    s.B + 1 ≤ intMax := by
  obtain ⟨_,_,credit,_⟩ := h
  omega

theorem distances_fit_from_total (h : Valid m s) (bound : s.T ≤ ptrMax) :
    s.L ≤ ptrMax ∧ s.H ≤ ptrMax := by
  obtain ⟨_,hl,credit,_⟩ := h
  omega

end CRust.MultipartLedger
