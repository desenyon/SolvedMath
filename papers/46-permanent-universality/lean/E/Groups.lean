module
public import E.Decay
public import Mathlib.GroupTheory.QuotientGroup.Finite

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] (M : Mix F) (W : AddSubgroup F)

def pre : AddSubgroup F where
  carrier := {x | ∀ d ∈ M.D, d*x ∈ W}
  zero_mem' := by intro d _;rw [mul_zero];exact W.zero_mem
  add_mem' := by
    intro x y hx hy d hd
    rw [mul_add]
    exact W.add_mem (hx d hd) (hy d hd)
  neg_mem' := by
    intro x hx d hd
    rw [mul_neg]
    exact W.neg_mem (hx d hd)

theorem pre_proper (h : W ≠ ⊤) : pre M W ≠ ⊤ := by
  intro e
  apply h
  apply W.eq_top_iff'.mpr
  intro x
  have w : M.b⁻¹ * x ∈ pre M W := e.symm ▸ AddSubgroup.mem_top _
  simpa only [mul_inv_cancel_left₀ M.nz] using w M.b M.mem

def tag (x : F) : F ⧸ W := QuotientAddGroup.mk' W x

theorem tag_add (x y : F) : tag W (x+y) = tag W x + tag W y :=
  map_add (QuotientAddGroup.mk' W) _ _

theorem tag_zero (x : F) : tag W x = 0 ↔ x ∈ W := QuotientAddGroup.eq_zero_iff _

theorem tag_eq (x y : F) : tag W x = tag W y ↔ x-y ∈ W := by
  rw [← tag_zero]
  unfold tag
  rw [map_sub,sub_eq_zero]

variable [Fintype F]
abbrev groups (F : Type) [Field F] [Fintype F] : Fintype (AddSubgroup F) :=
  Fintype.ofInjective (fun W : AddSubgroup F => (W : Set F)) SetLike.coe_injective

def stabilize : Subfield F where
  carrier := {a | ∀ x ∈ W, a*x ∈ W}
  zero_mem' := by intro x _;rw [zero_mul];exact W.zero_mem
  one_mem' := by intro x hx;rw [one_mul];exact hx
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact W.add_mem (ha x hx) (hb x hx)
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact W.neg_mem (ha x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)
  inv_mem' := by
    intro a ha x hx
    by_cases h : a = 0
    · rw [h,inv_zero,zero_mul];exact W.zero_mem
    let f : W → W := fun z => ⟨a*z.val,ha z z.property⟩
    have u : Injective f := fun _ _ e => Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val e))
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective u ⟨x,hx⟩
    have e : a*y.val = x := congrArg Subtype.val hy
    rw [← e,inv_mul_cancel_left₀ h]
    exact y.property

theorem shrink (hw : W ≠ ⊤) (hz : W ≠ ⊥) :
    Fintype.card (pre M W) < Fintype.card W := by
  let f : pre M W → W := fun z => ⟨M.b*z.val,z.property M.b M.mem⟩
  have u : Injective f := fun _ _ e => Subtype.ext (mul_left_cancel₀ M.nz (congrArg Subtype.val e))
  apply lt_of_le_of_ne (Fintype.card_le_of_injective f u)
  intro h
  have g := (Fintype.bijective_iff_injective_and_card f).mpr ⟨u,h⟩
  have e : stabilize W = ⊤ := by
    apply M.gen
    intro d hd x hx
    obtain ⟨y,hy⟩ := g.2 ⟨x,hx⟩
    have a : M.b * y.val = x := congrArg Subtype.val hy
    rw [← a,← mul_assoc,div_mul_cancel₀ _ M.nz]
    exact y.property d hd
  rw [ne_eq,W.eq_bot_iff_forall] at hz
  push Not at hz
  obtain ⟨x,hx,t⟩ := hz
  apply hw
  apply W.eq_top_iff'.mpr
  intro z
  have a : z/x ∈ stabilize W := by rw [e];trivial
  simpa only [div_mul_cancel₀ _ t] using a x hx
