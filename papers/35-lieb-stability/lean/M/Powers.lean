module
public import M.Polar

@[expose] public section
noncomputable section
namespace Modulus
open Finset RCLike
variable {𝕜 : Type} [RCLike 𝕜] {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

def Control (𝕜 I D : Type) [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype D]
    (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Option I → D → 𝕜, unitRows u → ∀ z, box 1 z →
    ∀ i, ‖form (u i) z‖ ^ r ≤ C * size (flatten u) z

theorem Control.raise {r l : ℕ} (h : Control 𝕜 I D r) (hl : r ≤ l) : Control 𝕜 I D l := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(Fintype.card D : ℝ)^(l-r)*C, by positivity, ?_⟩
  intro u hu z hz i
  have h0 := form_le (hu.small i) hz
  rw [mul_one] at h0
  calc
    _ = ‖form (u i) z‖^(l-r)*‖form (u i) z‖^r := by rw [← pow_add,Nat.sub_add_cancel hl]
    _ ≤ (Fintype.card D : ℝ)^(l-r)*(C * size (flatten u) z) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 _) (h u hu z hz i)
        (by positivity) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem power (𝕜 I D : Type) [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype D] :
    Control 𝕜 I D (Fintype.card (Option I)) := by
  obtain ⟨K,hK,hw⟩ := witness_aux 𝕜 D (univ : Finset (Option I))
  let L := (Fintype.card D : ℝ) * K
  have hk : 0 ≤ K := by linarith
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨Fintype.card (Option I) * (L * (L+L)^Fintype.card I),by positivity,?_⟩
  intro u hu z hz i
  obtain ⟨x,hx,h⟩ := hw u hu
  let c := form (u i) z
  let t := form (u i) x
  have ht : ‖t‖ ≤ L := form_le (hu.small i) hx
  have hc : ‖c‖ ≤ Fintype.card D := by simpa using form_le (hu.small i) hz
  let a := fun d => c * x d
  let b := fun d => a d + -t * z d
  have ha (d) : ‖a d‖ ≤ L := by
    unfold a
    rw [norm_mul]
    exact mul_le_mul hc (hx d) (norm_nonneg _) (by positivity)
  have hb : box (L+L) b := by
    intro d
    apply (norm_add_le _ _).trans
    apply add_le_add (ha d)
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz d)).trans ht
  have h1 : polynomial u b = 0 := by
    apply prod_eq_zero (mem_univ i)
    unfold b a
    rw [add_form,scale_form,scale_form]
    change c*t + -t*c = 0
    ring
  have h2 : polynomial u a = c ^ Fintype.card (Option I) * polynomial u x := by
    simp only [polynomial,a,scale_form,prod_mul_distrib,prod_const,card_univ]
  have h3 : 1 ≤ ‖polynomial u x‖ := by
    rw [polynomial,norm_prod]
    exact one_le_prod₀ (fun j hj => h j hj)
  have he := telescope u (a:=a) (M:=L+L) (fun d => (ha d).trans (le_add_of_nonneg_right hl))
    hb t z (fun d => by unfold b; ring)
  rw [h1,sub_zero,h2,norm_mul,norm_pow] at he
  apply (le_mul_of_one_le_right (pow_nonneg (norm_nonneg c) _) h3).trans
  apply he.trans
  have hs := size_nonneg (flatten u) z
  gcongr

end Modulus
