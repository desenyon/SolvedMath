module
public import N.Positive
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset Equiv
open scoped ComplexOrder

variable {A B C S X : Form}

def top (X Y A C : Form) := disc ![X,Y,A,C]

theorem top_star (X Y A C : Form) :
    star (top X Y A C) = top Xᴴ Yᴴ Aᴴ Cᴴ := by
  let V : I → Form := ![X,Y,A,C]
  have he : ![Xᴴ,Yᴴ,Aᴴ,Cᴴ] = fun i : I => (V i)ᴴ := by
    funext i; fin_cases i <;> rfl
  unfold top
  rw [he,←disc_tr (fun i : I => (V i)ᴴ)]
  change star (disc V) = _
  simp only [disc,star_sum,star_mul,star_prod,signR,star_intCast,
    transpose_apply,conjTranspose_apply,mul_comm]

theorem top_swap (X Y A C : Form) : top X Y A C = top X Y C A := by
  let V : I → Form := ![X,Y,C,A]
  let p : Perm I := swap 2 3
  have he : ![X,Y,A,C] = fun i : I => V (p i) := by
    funext i; fin_cases i <;> simp [V,p,swap_apply_def]
  change top X Y A C = disc V
  rw [top,he]
  simp only [disc,mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun τ =>
    Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
  rw [←Equiv.prod_comp p (fun i => V i (σ i) (τ i))]
  have hp : signR p = -1 := by simp [p,signR,Perm.sign_swap (by decide : (2:I) ≠ 3)]
  have h (r : Perm I) : signR (r*p) = -signR r := by
    rw [←mul_neg_one,←hp]
    simp [signR]
  simp [h]

theorem top_act (X Y A C S : Form) :
    top (act S X) (act S Y) (act S A) (act S C) =
      S.det * (star S.det * top X Y A C) := by
  have e : ![act S X,act S Y,act S A,act S C] =
      fun i : I => Sᴴ * (![X,Y,A,C] i) * S := by funext i; fin_cases i <;> rfl
  unfold top
  rw [e,disc_right,disc_left,det_conjTranspose]

theorem top_fac (X Y A C : Form) : top X Y A C =
    ∑ τ : Perm I, ∑ σ : Perm I, signR τ * (signR σ *
      (X (σ 0) (τ 0) * (Y (σ 1) (τ 1) * (A (σ 2) (τ 2) * C (σ 3) (τ 3))))) := by
  simp [top,disc,Fin.prod_univ_succ,mul_sum]

def wedge (A C : Form) : Form →ₗ[ℂ] Form →ₗ[ℂ] ℂ where
  toFun X := {
    toFun := fun Y => top X Y A C
    map_add' := by
      intro Y Z; simp only [top_fac,Matrix.add_apply,add_mul,mul_add,sum_add_distrib]
    map_smul' := by
      intro c Y; simp only [top_fac,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change top (X+Y) Z A C = top X Z A C + top Y Z A C
    simp only [top_fac,Matrix.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    change top (c • X) Y A C = c * top X Y A C
    simp only [top_fac,Matrix.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def lef (A B C : Form) := wedge A C - wedge B Bᴴ
theorem lef_apply (A B C X Y : Form) :
    lef A B C X Y = top X Y A C - top X Y B Bᴴ := rfl

theorem lef_kernel (A B C X : Form) :
    lef A B C X = 0 ↔ ∀ Y, top X Y A C = top X Y B Bᴴ := by
  simp [LinearMap.ext_iff,lef_apply,sub_eq_zero]

theorem star_kernel (h : Positive A B C) (hx : lef A B C X = 0) :
    lef A B C Xᴴ = 0 := by
  rw [lef_kernel] at hx ⊢
  intro Y
  have he := congrArg star (hx Yᴴ)
  rw [top_star,top_star,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    (first h).isHermitian.eq,(last h).isHermitian.eq,top_swap _ _ Bᴴ] at he
  exact he

theorem act_kernel (hx : lef A B C X = 0) (hs : S.det ≠ 0) :
    lef (act S A) (act S B) (act S C) (act S X) = 0 := by
  rw [lef_kernel] at hx ⊢
  intro Y
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hs
  have he : act S (act S⁻¹ Y) = Y := by
    rw [act_act,Matrix.nonsing_inv_mul S hdet]
    simp [act]
  have hs' : (act S B)ᴴ = act S Bᴴ := by simp [act,Matrix.mul_assoc]
  rw [hs',←he,top_act,top_act,hx]
end Nakano
