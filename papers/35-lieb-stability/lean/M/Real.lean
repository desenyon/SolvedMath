module
public import M.Powers

@[expose] public section
noncomputable section
namespace Modulus
open Finset
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

theorem drop_sq (a b : I → ℝ) (ha : ∀ i, 1 ≤ ‖a i‖) (hb : ∀ i, ‖b i‖ ≤ ‖a i‖)
    (i : I) : ‖b i‖ ^ 2 ≤
      (∏ j, a j)^2 - (∏ j, (a j + b j)) * (∏ j, (a j - b j)) := by
  have h (j) : 0 ≤ a j ^ 2 - b j ^ 2 := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
    simp only [Real.norm_eq_abs,sq_abs] at he
    exact sub_nonneg.mpr he
  have h1 (j) : 1 ≤ a j ^ 2 := by
    simpa only [Real.norm_eq_abs,sq_abs,one_pow] using pow_le_pow_left₀ zero_le_one (ha j) 2
  rw [Real.norm_eq_abs,sq_abs,← prod_pow,← prod_mul_distrib]
  simp only [←sq_sub_sq]
  let s := univ.erase i
  have hp : 1 ≤ ∏ j ∈ s, a j ^ 2 := one_le_prod₀ (fun j _ => h1 j)
  have hh : ∏ j ∈ s, (a j ^ 2 - b j ^ 2) ≤ ∏ j ∈ s, a j ^ 2 :=
    prod_le_prod₀ (fun j _ => h j) (fun j _ => sub_le_self _ (sq_nonneg _))
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun j => a j ^ 2 - b j ^ 2) (mem_univ i)]
  linarith only [mul_le_mul_of_nonneg_right hh (h i),le_mul_of_one_le_left (sq_nonneg (b i)) hp]

theorem drop_upper {x y z W L : ℝ} (hx : ‖x‖ ≤ W) (hy : ‖y‖ ≤ W)
    (h : ‖x - y‖ ≤ L) (g : ‖x - z‖ ≤ L) :
    x^2 - y*z ≤ W*L+W*L := by
  rw [show x^2 - y*z = x*(x-y)+y*(x-z) by ring]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hx h (abs_nonneg _) ((abs_nonneg _).trans hx)
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hy g (abs_nonneg _) ((abs_nonneg _).trans hy)

omit [DecidableEq I] in
theorem polynomial_le {u : I → D → ℝ} (hu : unitRows u) {M : ℝ} {x : D → ℝ}
    (hx : box M x) : ‖polynomial u x‖ ≤ (Fintype.card D * M) ^ Fintype.card I := by
  rw [polynomial,norm_prod,← card_univ (α:=I),← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => form_le (hu.small i) hx)

theorem real_power (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] :
    Control ℝ I D 2 := by
  obtain ⟨K,hK,hw⟩ := witness_aux ℝ D (univ : Finset (Option I))
  let c := (Fintype.card D : ℝ) + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have hk : 0 ≤ K := by linarith
  let M := c*K+1
  have hm : 0 ≤ M := by unfold M; positivity
  let W := (Fintype.card D * M) ^ Fintype.card (Option I)
  let L := (Fintype.card (Option I) : ℝ) * M^Fintype.card I
  refine ⟨W*L+W*L,by unfold W L; positivity,?_⟩
  intro u hu z hz i
  obtain ⟨w,hw',h⟩ := hw u hu
  let x := fun d => c * w d
  let y := fun d => x d + z d
  let v := fun d => x d + (-1:ℝ) * z d
  have h0 (d) : ‖x d‖ ≤ c*K := by
    unfold x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hw' d) hc
  have hx : box M x := fun d => (h0 d).trans (by unfold M; linarith)
  have hy : box M y := fun d => (norm_add_le _ _).trans (add_le_add (h0 d) (hz d))
  have hv : box M v := by
    intro d
    apply (norm_add_le _ _).trans
    exact add_le_add (h0 d) (by simpa using hz d)
  have h1 (j) : c ≤ ‖form (u j) x‖ := by
    unfold x
    rw [scale_form,norm_mul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact le_mul_of_one_le_right hc (h j (mem_univ _))
  have h2 (j) : 1 ≤ ‖form (u j) x‖ := le_trans (by unfold c; simp) (h1 j)
  have h3 (j) : ‖form (u j) z‖ ≤ ‖form (u j) x‖ := by
    apply (form_le (hu.small j) hz).trans
    exact le_trans (by unfold c; linarith) (h1 j)
  have he : ‖form (u i) z‖ ^ 2 ≤ polynomial u x ^ 2 - polynomial u y * polynomial u v := by
    simp only [polynomial,y,v,add_form,scale_form]
    simpa only [neg_one_mul,← sub_eq_add_neg] using
      drop_sq (fun j => form (u j) x) (fun j => form (u j) z) h2 h3 i
  have ht := telescope u hx hy (-1) z (fun d => by unfold y; ring)
  have ht' := telescope u hx hv 1 z (fun d => by unfold v; ring)
  simp only [norm_neg,norm_one,one_mul] at ht ht'
  apply he.trans
  rw [add_mul,mul_assoc]
  exact drop_upper (polynomial_le hu hx) (polynomial_le hu hy) ht ht'

end Modulus
