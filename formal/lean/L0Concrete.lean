import L0Boundary
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem typed (x : Nat) (hx : x < 2^64) :
    CInt.checked ty x = some (x : Int) := by
  have fit : CInt.fits ty x = true := by
    simp [CInt.fits,ty,CInt.upper,CInt.lower,CInt.modulus]
    omega
  simp [CInt.checked,fit]

theorem eval_mul (x : Nat) (hx : x < 2^64)
    (boundOK : CInt.checked ty (2*x) = some (2*x : Int)) (env : Nat → Option CInt.Val) :
    CInt.eval env (expr x) = some ⟨ty,2*x⟩ := by
  have two : CInt.checked ty 2 = some 2 := rfl
  have run : CInt.binary .mul ty ⟨ty,x⟩ ⟨ty,2⟩ = some (2*x : Int) := by
    change CInt.checked ty ((x : Int) * 2) = _
    rw [Int.mul_comm]
    exact boundOK
  simp [expr,CInt.eval,typed x hx,two,run]

def definition (x i v : Nat) : Definitions :=
  [(0,⟨⟨ty,2*x⟩,.expression (expr x),0,v,1,i⟩)]

theorem concrete_product (x y : Nat) (hx : x < 2^64)
    (boundOK : CInt.checked ty (2*x) = some (2*x : Int)) (h i v) :
    allNextPoints (specialized x y) (atPC h i v 1 head) =
      some [⟨0,v+1,head,h,definition x i v,i⟩] := by
  have inst : executeInstruction (specialized x y) ⟨head,h,[],0,v,1,i⟩ (.defineScalar (expr x)) =
      some ⟨head,h,definition x i v,1,v,1,i⟩ := by
    unfold executeInstruction
    simp only [scalarResult,eval_mul x hx boundOK,Option.bind_eq_bind,Option.some_bind]
    rfl
  have eff : evaluateEffects (specialized x y) (atPC h i v 1 head) [.defineScalar (expr x)] =
      some ⟨head,h,definition x i v,1,v,1,i⟩ := by
    change (executeInstruction (specialized x y) ⟨head,h,[],0,v,1,i⟩ (.defineScalar (expr x)) >>= fun a => some a) = _
    rw [inst]
    rfl
  have block : (specialized x y).blocks[(atPC h i v 1 head).pc]? =
      some ⟨[.defineScalar (expr x)],.edges [0]⟩ := rfl
  simp only [allNextPoints,block,eff,Option.bind_eq_bind,Option.some_bind]
  rfl

theorem concrete_exit (x y : Nat) (hx : x < 2^64) (h i v) :
    evaluateOutcomeAt .scalar (specialized x y) (atPC h i v 2 head) [] =
      some (⟨head,h,[],1,v,2,i⟩,(⟨.literal ty x,[],⟨ty,x⟩⟩ : ReturnEvidence)) := by
  have block : (specialized x y).blocks[(atPC h i v 2 head).pc]? =
      some ⟨[],.ret (.scalar (.literal ty x))⟩ := rfl
  have sig : (specialized x y).scalarSignature = some ⟨[],ty⟩ := rfl
  have eff : evaluateEffects (specialized x y) (atPC h i v 2 head) [] =
      some ⟨head,h,[],1,v,2,i⟩ := rfl
  simp only [evaluateOutcomeAt,evaluateReturnAt,block,sig,eff,returnFromFrame,CInt.eval,typed x hx,
    Option.bind_eq_bind,Option.some_bind]
  rfl
end CRust.ResourceCFG.L0Link
