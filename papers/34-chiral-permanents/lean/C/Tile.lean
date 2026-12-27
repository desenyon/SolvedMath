module
public import C.Pack
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace Chir
open Finset

abbrev Resid := ZMod bound
theorem cap : bound < base := by decide
theorem cap_pos : 0 < bound := by decide
instance instBound : NeZero bound := ⟨cap_pos.ne'⟩
def tile : ℕ → ℕ → ℕ
| 0,a => a
| n+1,a => let z := tile n a; z + (z <<< span n)

theorem tile_box (r a : ℕ) : tile r a = box r (fun _ => a) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [tile,box,ih,Nat.shiftLeft_eq,Nat.mul_comm]

def pick : (r : ℕ) → Fin r → Bool → ℕ
| 0,i,_ => Fin.elim0 i
| r+1,i,b => Fin.cases (if b then tile r (bound-1) <<< span r else tile r (bound-1))
    (fun j => let z := pick r j b; z + (z <<< span r)) i

theorem pick_box (r : ℕ) (i : Fin r) (b : Bool) :
    pick r i b = box r (fun u => if u i = b then bound-1 else 0) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      cases b <;> simp [pick,box,box_zero,tile_box,Nat.shiftLeft_eq,Nat.mul_comm]
    | succ i => simp [pick,box,ih,Nat.shiftLeft_eq,Nat.mul_comm]

variable {r : ℕ}
theorem gate {f : Bits r → ℕ} (h : ∀ u, f u < bound) (i : Fin r) (b : Bool) :
    box r f &&& pick r i b = box r (fun u => if u i = b then f u else 0) := by
  rw [pick_box,box_and (fun u => (h u).trans cap) (fun u => by split <;> exact Nat.lt_trans (by decide : _ < bound) cap)]
  apply congrArg (box r)
  funext u
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (h u)
  · exact Nat.and_zero _

theorem clip {f : Bits r → ℕ} (h : ∀ u, f u < base) :
    box r f &&& tile r (bound-1) = box r (fun u => f u % bound) := by
  rw [tile_box,box_and h (fun _ => by decide)]
  exact congrArg (box r) (funext fun u => Nat.and_two_pow_sub_one_eq_mod (f u) 160)

def parity (r : ℕ) (u : Bits r) : ℤ := ∏ i, if u i then -1 else 1

theorem parity_cases (u : Bits r) : parity r u = 1 ∨ parity r u = -1 := by
  unfold parity
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert i s h step => rw [prod_insert h];rcases step with p|p <;> rw [p] <;> cases u i <;> simp

def start : ℕ → ℕ → ℕ → ℕ
| 0,a,_ => a
| n+1,a,b => start n a b + (start n b a <<< span n)

theorem start_box (r a b : ℕ) :
    start r a b = box r (fun u => if parity r u = 1 then a else b) := by
  induction r generalizing a b with
  | zero => simp [box,start,parity]
  | succ r ih =>
    rw [start,ih,ih,box,Nat.shiftLeft_eq,mul_comm]
    have e : (fun u : Bits r => if parity (r+1) (Fin.cons false u) = 1 then a else b) =
        (fun u => if parity r u = 1 then a else b) := by simp [parity,Fin.prod_univ_succ];rfl
    rw [e]
    congr 2
    apply congrArg (box r)
    funext u
    have h : parity (r+1) (Fin.cons true u) = -parity r u := by simp [parity,Fin.prod_univ_succ]
    rw [h]
    rcases parity_cases u with p|p <;> rw [p] <;> norm_num
end Chir
