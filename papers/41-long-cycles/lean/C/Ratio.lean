module
public import C.Axis
public import C.Frame

@[expose] public section
noncomputable section
namespace LongCycles
open Real Finset
open scoped RealInnerProductSpace

variable {p : ℕ} {P : Mat (Index p)}

theorem representation (hp : Lorentz P) :
    ∃ (r : Fin p → ℝ) (x : Fin p → Space p) (b : Space p) (h u : ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, ‖x i‖ = 1) ∧ (‖b‖ = 1 ∨ b = 0) ∧ 0 < h ∧ 0 ≤ u ∧
      P B B * P D D = h^2 ∧ P B D = h*(1+2*u) ∧
      (∀ i j, i ≠ j → P (A i) (A j) = r i*r j*(1-⟪x i,x j⟫)) ∧
      ∀ i, P (A i) B * P (A i) D = h*r i^2*(1+u*(1-⟪x i,b⟫^2)) := by
  let a := √(P B B)
  let c := √(P D D)
  have ha : 0 < a := sqrt_pos.mpr (hp.1 _ _)
  have hc : 0 < c := sqrt_pos.mpr (hp.1 _ _)
  have ha' : P B B = a^2 := (sq_sqrt (hp.1 _ _).le).symm
  have hc' : P D D = c^2 := (sq_sqrt (hp.1 _ _).le).symm
  let L := √((1+P B D/(a*c))/2)
  have hh := hp.1 B D
  have hL : 0 < L := by unfold L; positivity
  have hL' : P B D = a*c*(2*L^2-1) := by
    unfold L
    rw [sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨r,x,b,hr,hx,hb,he,h1,h2⟩ := centered_disk hp ha hc hL ha' hc' hL'
  let v := ‖b‖⁻¹ • b
  have hv : ‖v‖ = 1 ∨ v = 0 := by
    by_cases h : b = 0
    · right; simp [v,h]
    · left; unfold v; rw [norm_smul,norm_inv,norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hv' : b = ‖b‖ • v := by
    by_cases h : b = 0
    · simp [h]
    · unfold v; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
  let u := L^2 * ‖b‖^2
  have hu : L^2 = 1+u := by unfold u; linarith
  refine ⟨r,x,v,a*c,u,hr,hx,hv,by positivity,by unfold u; positivity,?_,?_,he,?_⟩
  · rw [ha',hc',mul_pow]
  · rw [hL',hu]; ring
  · intro i
    rw [h1,h2,show ⟪x i,b⟫ = ‖b‖*⟪x i,v⟫ by conv_lhs => rw [hv',real_inner_smul_right]]
    calc
      _ = a*c*r i^2*(L^2-u*⟪x i,v⟫^2) := by unfold u; ring
      _ = _ := by rw [hu]; ring

variable [NeZero p]

def ratio (P : Mat (Index p)) :=
  P B D * (P B B * P D D)^(p/2) * (∏ i, P (A i) (A (i+1))) /
    ∏ i, (P (A i) B * P (A i) D)

theorem cancel_ratio (ho : Odd p) {h u : ℝ} {r e y : Fin p → ℝ}
    (hh : 0 < h) (hr : ∀ i, 0 < r i) (hb : P B B * P D D = h^2)
    (hd : P B D = h*(1+2*u)) (he : ∀ i, P (A i) (A (i+1)) = r i*r (i+1)*(2*e i))
    (hf : ∀ i, P (A i) B * P (A i) D = h*r i^2*(1+u*y i)) :
    ratio P = 2^p * (amp y u * ∏ i, e i) := by
  have h0 : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  have hs : ∏ i, r (i+1) = ∏ i, r i := Equiv.prod_comp (Equiv.addRight 1) r
  have ht : h^p = h*(h^2)^(p/2) := by
    rw [← pow_mul,← pow_succ']
    congr 1
    obtain ⟨k,hk⟩ := ho; omega
  unfold ratio amp den
  simp_rw [hb,hd,he,hf,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow,hs,ht]
  have h1 := h0.ne'
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem upper (hp : 7 ≤ p) (ho : Odd p) (hP : Lorentz P) :
    ratio P ≤ (1+cos (π/p))^p := by
  obtain ⟨r,x,b,h,u,hr,hx,hb,hh,hu,h1,h2,he,hf⟩ := representation hP
  have hn (i : Fin p) : i ≠ i+1 := by
    intro hi
    have ht : (0:Fin p) = 1 := add_left_cancel ((add_zero i).trans hi)
    have hv := congrArg Fin.val ht
    simp [Nat.mod_eq_of_lt (show 1 < p by omega)] at hv
  have hed (i : Fin p) : P (A i) (A (i+1)) = r i * r (i+1) * (2*chord x i) := by
    rw [he i (i+1) (hn i),chord]; ring
  rw [cancel_ratio (y := weight (fun i => ⟪x i,b⟫)) ho hh hr h1 h2 hed hf,← K_formula]
  exact mul_le_mul_of_nonneg_left (spherical hp ho x b hx hb hu) (by positivity)
