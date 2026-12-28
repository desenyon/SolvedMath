module
public import C.Gram

@[expose] public section
noncomputable section
namespace LongCycles
open Matrix Real
open scoped RealInnerProductSpace

abbrev Index (p : ℕ) := Fin p ⊕ Bool
variable {p : ℕ} {P : Mat (Index p)}
def A (i : Fin p) : Index p := .inl i
def B : Index p := .inr false
def D : Index p := .inr true
abbrev Space (p : ℕ) := EuclideanSpace ℝ (Index p)

theorem center (hp : Lorentz P) {a c L : ℝ} (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (ha' : P B B = a^2) (hc' : P D D = c^2) (hL' : P B D = a*c*(2*L^2-1)) :
    ∃ w : Index p → ℝ, w ⬝ᵥ P *ᵥ w = 1 ∧ (∀ i, 0 < (P *ᵥ w) i) ∧
      (P *ᵥ w) B = a*L ∧ ∀ i, P i B/a + P i D/c = 2*L*(P *ᵥ w) i := by
  let w : Index p → ℝ := Pi.single B (1/(2*L*a)) + Pi.single D (1/(2*L*c))
  have he (i) : (P *ᵥ w) i = P i B * (1/(2*L*a)) + P i D * (1/(2*L*c)) := by
    simp only [w,mulVec, dotProduct_add,dotProduct_single]
  have hb : (P *ᵥ w) B = a*L := by rw [he,ha',hL']; field_simp; ring
  have hd : (P *ᵥ w) D = c*L := by rw [he,hp.sym D B,hL',hc']; field_simp; ring
  refine ⟨w,?_,?_,hb,?_⟩
  · change (Pi.single B _ + Pi.single D _) ⬝ᵥ P *ᵥ w = _
    rw [add_dotProduct,single_dotProduct,single_dotProduct,hb,hd]
    field_simp
    ring
  · intro i
    rw [he]
    have := hp.1 i B
    have := hp.1 i D
    positivity
  · intro i
    rw [he]
    field_simp

theorem centered_disk (hp : Lorentz P) {a c L : ℝ} (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (ha' : P B B = a^2) (hc' : P D D = c^2) (hL' : P B D = a*c*(2*L^2-1)) :
    ∃ (r : Fin p → ℝ) (x : Fin p → Space p) (b : Space p),
      (∀ i, 0 < r i) ∧ (∀ i, ‖x i‖ = 1) ∧ L^2 * (1-‖b‖^2) = 1 ∧
      (∀ i j, i ≠ j → P (A i) (A j) = r i*r j*(1-⟪x i,x j⟫)) ∧
      (∀ i, P (A i) B = a*L*r i*(1-⟪x i,b⟫)) ∧
      (∀ i, P (A i) D = c*L*r i*(1+⟪x i,b⟫)) := by
  obtain ⟨w,hw,hr,hb,he⟩ := center hp ha hc hL ha' hc' hL'
  let r := P *ᵥ w
  let d : Index p → ℝ := Sum.elim (fun i => P (A i) (A i)) (fun _ => 0)
  have hd : 0 ≤ d := by
    intro i
    cases i with
    | inl i => exact (hp.1 _ _).le
    | inr i => exact le_rfl
  obtain ⟨x,hx⟩ := disk hp hw hr hd
  change ∀ i j, r i*r j*(1-⟪x i,x j⟫) = _ at hx
  have hc1 (i) : P (A i) B = a*L*r (A i)*(1-⟪x (A i), x B⟫) := by
    have ht := hx (A i) B
    rw [show r B = _ from hb,diagonal_apply_ne _ (by simp [A,B]),sub_zero] at ht
    rw [mul_comm (a*L),ht]
  refine ⟨fun i => r (A i),fun i => x (A i),x B,fun i => hr _,?_,?_,?_,hc1,?_⟩
  · intro i
    have ht := hx (A i) (A i)
    rw [diagonal_apply_eq,show d (A i) = P (A i) (A i) by rfl,sub_self,
      real_inner_self_eq_norm_sq] at ht
    have hh : 0 < r (A i) := hr _
    have := (mul_eq_zero.mp ht).resolve_left (by positivity)
    nlinarith [norm_nonneg (x (A i))]
  · have ht := hx B B
    rw [show r B = _ from hb,diagonal_apply_eq,show d B = 0 by rfl,sub_zero,ha',
      real_inner_self_eq_norm_sq] at ht
    apply mul_left_cancel₀ (show a^2 ≠ 0 by positivity)
    linarith only [ht]
  · intro i j hij
    rw [hx,diagonal_apply_ne _ (by simpa [A] using hij),sub_zero]
  · intro i
    have ht := he (A i)
    rw [hc1] at ht
    change _ = 2*L*r (A i) at ht
    field_simp at ht
    linarith only [ht]
