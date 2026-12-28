module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Shift
open Function

variable {m g h : ℕ} [NeZero m] [NeZero g] [NeZero h]
abbrev Dig (g h : ℕ) := ZMod h × ZMod g
abbrev Side (g h : ℕ) := Bool × Dig g h

def pack (m : ℕ) (a : Dig g h) : ZMod m := ↑(a.1.val * g + a.2.val)

omit [NeZero m] [NeZero h] in
theorem down (e : m = h*g) (a : Dig g h) :
    ZMod.castHom (show g ∣ m from ⟨h,e.trans (Nat.mul_comm _ _)⟩)
      (ZMod g) (pack m a) = a.2 := by
  rw [pack,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    mul_zero,zero_add,ZMod.natCast_zmod_val]

omit [NeZero m] in
theorem pack_inj (e : m = h*g) : Injective (@pack g h m) := by
  intro x y w
  have b (v : Dig g h) : (pack m v).val = v.1.val*g+v.2.val := by
    rw [pack,ZMod.val_natCast,Nat.mod_eq_of_lt]
    have d := Nat.mul_le_mul_right g (show v.1.val + 1 ≤ h from v.1.val_lt)
    rw [Nat.add_mul,Nat.one_mul] at d
    exact lt_of_lt_of_le (Nat.add_lt_add_left v.2.val_lt _) (e.symm ▸ d)
  have u := congrArg ZMod.val w
  rw [b,b] at u
  have v := down e x
  rw [w,down e] at v
  rw [←v] at u
  exact Prod.ext (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right (NeZero.pos g)
    (Nat.add_right_cancel u))) v.symm

def adjust (s : Bool) (z : Dig g h) : Dig g h :=
  (z.1, z.2 - if s then 1 else 0)

def flag (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool)
    (i j : Side g h) := r i.1 i.2.2 && c j.1 j.2.1

def digit (m : ℕ) (s : Bool) : ZMod m := if s then 1 else 0

def tile (m : ℕ) (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool)
    (i j : Side g h) : ZMod m :=
  pack m i.2 + pack m (adjust (flag r c i j) j.2) + digit m (flag r c i j)

theorem row (e : m = h*g) (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool)
    (i : Side g h) (b : Bool) :
    Bijective (fun j : Dig g h => tile m r c i (b,j) - digit m (flag r c i (b,j))) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Dig,ZMod.card,e]⟩
  intro j k v
  simp only [tile,add_sub_cancel_right,add_right_inj] at v
  have w := pack_inj e v
  obtain ⟨u,t⟩ := Prod.mk.inj w
  simp only [flag,u,sub_eq_add_neg] at t
  exact Prod.ext u (add_right_cancel t)

theorem col (e : m = h*g) (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool)
    (j : Side g h) (b : Bool) :
    Bijective (fun i : Dig g h => tile m r c (b,i) j) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Dig,ZMod.card,e]⟩
  intro i k v
  let f := ZMod.castHom (show g ∣ m from ⟨h,e.trans (Nat.mul_comm _ _)⟩) (ZMod g)
  have low (x : Dig g h) : f (tile m r c (b,x) j) = x.2 + j.2.2 := by
    unfold tile
    simp only [f,map_add,down e,adjust]
    cases flag r c (b,x) j <;> simp only [digit,Bool.false_eq_true,↓reduceIte,map_one,map_zero,add_assoc,sub_add_cancel,sub_zero,add_zero]
  have t := congrArg f v
  rw [low,low,add_left_inj] at t
  simp only [tile,flag,t,add_left_inj] at v
  exact pack_inj e v
