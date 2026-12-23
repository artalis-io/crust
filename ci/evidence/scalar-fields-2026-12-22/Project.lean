import Predicate
namespace CRust.ResourceCFG.Fields

-- The two successors are deliberately both checked for field tests.
def splitTerm (r yes no : Nat) : Atom → Term
  | .present => .present r yes no
  | _ => .edges [yes,no]

def Admits (p : Program) (s : Store) (r : Nat) (v : View) :=
  ∀ y n, successors p s (.present r y n) = some [⟨if v.live then y else n,s⟩]

theorem step {p s r v} (h : Admits p s r v) {a b} (ok : inspect v a = some b) (y n : Nat) :
    ∃ xs, successors p s (splitTerm r y n a) = some xs ∧
      Fact.mk (if b then y else n) s ∈ xs := by
  cases a with
  | present =>
    obtain rfl := Option.some.inj ok
    exact ⟨_,h y n,List.mem_singleton.mpr rfl⟩
  | flag | tagEq =>
    exact ⟨[⟨y,s⟩,⟨n,s⟩],rfl,by cases b <;> simp⟩

inductive Path (p : Program) (s : Store) (r : Nat) : Branch → List Atom → Bool → Prop where
  | done : Path p s r (.leaf b) [] b
  | next {a t f l b} (c : Bool) :
      (∀ y n, ∃ xs, successors p s (splitTerm r y n a) = some xs ∧
        Fact.mk (if c then y else n) s ∈ xs) →
      Path p s r (if c then t else f) l b → Path p s r (.split a t f) (a::l) b

theorem project {p s r v} (h : Admits p s r v) (e : Predicate) {l b}
    (ok : source v e = (l,some b)) :
    Path p s r (plan e (.leaf true) (.leaf false)) l b := by
  rw [← exact_trace] at ok
  generalize plan e (.leaf true) (.leaf false) = tree at *
  induction tree generalizing l with
  | leaf bit =>
    simp [trace] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .done
  | split a t f it iff' =>
    cases ha : inspect v a with
    | none => simp [trace,thenDo,ha] at ok
    | some c =>
      cases c
      · cases ht : trace v f with
        | mk xs z =>
          simp [trace,thenDo,ha,ht] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .next false (step h ha) (iff' ht)
      · cases ht : trace v t with
        | mk xs z =>
          simp [trace,thenDo,ha,ht] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .next true (step h ha) (it ht)
end CRust.ResourceCFG.Fields
