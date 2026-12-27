import Link
namespace Crust2.Link.Tests
open CRust.ResourceCFG
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- R1 coordinates are test data only. The production emitter has no such constants.
def allocation : Site := ⟨32,"CallExpr","","acquire",[33,35,37],[], "other","",""⟩
def free : Site := ⟨13,"CallExpr","","release",[14,16,20,23],[-1], "other","",""⟩
def foreign : Site := ⟨16,"CallExpr","","unknown-call",[17,19],[], "other","",""⟩
def branch : Site := ⟨13,"IfStmt","","",[14,18],[18,21], "other","",""⟩
def lower : Site := ⟨14,"BinaryOperator","<","",[15,17],[], "i32","",""⟩
def upper : Site := ⟨22,"BinaryOperator",">","",[23,25],[], "i32","",""⟩

def addr (j : Nat) : View := ⟨0,.created j,4096,0⟩
def obs (x : Option (Store × AllocationHistory)) (slot : Nat) :=
  x.map fun (s,h) => (s[slot]?, (h.live slot).map LiveAllocation.identity, h.next)
def outcome (i : Nat) := (fork allocation 16 0 i).map fun (f,h) =>
  (f.pc, f.store[0]?, (h.live 0).map LiveAllocation.identity,h.next)
theorem acquired : outcome 0 = some (1,some (.bytes (some 2) 3 0),some (.created 0),1) := by rfl
theorem missed : outcome 1 = some (2,some .null,none,0) := by rfl
theorem zeroRequest : (fork allocation 0 0 0).isNone = true := by rfl
theorem opaqueOwner : current owned (allocated 16 0) (addr 0) = true ∧
    ((allocated 16 0).live 0).bind LiveAllocation.fields = none := ⟨rfl,rfl⟩
theorem nonNullInsufficient : current empty (allocated 16 0) (addr 0) = false := by rfl
def dropAt (v : View) (n : Nat) := release free (pool 16) owned (allocated 16 0) v 2 n
theorem dropped : obs (dropAt (addr 0) 16) 0 = some (some .empty,none,1) := by rfl
theorem wrongSize : (dropAt (addr 0) 15).isNone = true := by rfl
theorem interior : (dropAt {addr 0 with offset := 1} 16).isNone = true := by rfl
theorem wrongAllocator :
    (release free (pool 16) owned (allocated 16 0) (addr 0) 1 16).isNone = true := by rfl
def moved := transfer (pool 16) owned (allocated 16 0) (addr 0) 1
theorem transfer_once : obs moved 0 = some (some .empty,none,1) ∧
    obs moved 1 = some (some (.bytes (some 2) 3 0),some (.created 0),1) := ⟨rfl,rfl⟩
theorem blocksLoan :
    (release free (pool 16) (owned.set 4 (.loan .shared 0)) (allocated 16 0) (addr 0) 2 16).isNone = true := by rfl
def reacquire := do
  let (s,h) ← dropAt (addr 0) 16
  let (f,h') ← successorWithHistory (pool 16) s h acquire 0
  return (current f.store h' (addr 0),current f.store h' (addr 1))
theorem addressReuse : (addr 0).address = (addr 1).address ∧ reacquire = some (false,true) := ⟨rfl,rfl⟩

-- The two ordinary signed-int assignments in the inventory are a test of
-- general binary comparison and guarded assignment. No arithmetic narrowing.
def selection (x : Int) := do
  let first ← guardedAssign .lt x 1 1
  guardedAssign .gt first 9 9

theorem selection_exact (x : Int) (fits : CInt.fits i32 x = true) :
    selection x = some (if x < 1 then 1 else if 9 < x then 9 else x) := by
  have one : CInt.fits i32 1 = true := by decide
  have nine : CInt.fits i32 9 = true := by decide
  have lt (y : Int) : CInt.binary .lt i32 ⟨i32,y⟩ ⟨i32,1⟩ = some (if y < 1 then 1 else 0) := by
    change some (if decide (y < 1) then (1:Int) else 0) = _
    simp
  have gt (y : Int) : CInt.binary .gt i32 ⟨i32,y⟩ ⟨i32,9⟩ = some (if 9 < y then 1 else 0) := by
    change some (if decide (9 < y) then (1:Int) else 0) = _
    simp
  by_cases a : x < 1
  · simp [selection,guardedAssign,signed,CInt.checked,fits,one,nine,lt,gt,a]
  · by_cases b : 9 < x <;> simp [selection,guardedAssign,signed,CInt.checked,fits,one,nine,lt,gt,a,b]

theorem signedBounds : signed .add (-2) 1 = some (-1) ∧
    signed .add 2147483647 1 = none ∧ CInt.convert i32 2147483648 = none ∧
    CInt.convert i32 (-2147483649) = none := by decide +kernel
theorem compareVC : "promotion" ∈ generate lower ∧ "promotion" ∈ generate upper := by decide +kernel
theorem denied : "unresolved-effect" ∈ generate foreign := by decide +kernel
theorem wrongEdge : recorded branch {branch with edges := [21,18]} (generate branch) = false := by decide +kernel
theorem wrongAction : recorded allocation {allocation with effect := "release"} (generate allocation) = false := by decide +kernel
theorem lostFrame : recorded allocation allocation ((generate allocation).erase "failure-frame") = false := by decide +kernel
theorem missingLeaf : prerequisites (.verified "receipt") ["live","permission"] ["live"] = false ∧
    prerequisites (.external "contract") ["live"] [] = false ∧
    prerequisites .unresolved ["live"] ["live"] = false := by decide +kernel
end Crust2.Link.Tests
