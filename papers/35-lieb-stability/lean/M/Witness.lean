module
public import M.Exchange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset RCLike
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜]
variable {I D : Type} [Fintype D]

def unitRows (u : I → D → 𝕜) : Prop := ∀ i, gram u i i = 1

def box (K : ℝ) (x : D → 𝕜) : Prop := ∀ d, ‖x d‖ ≤ K

def form (v x : D → 𝕜) := ∑ d, v d * x d

theorem energy (v : D → 𝕜) (h : ∑ d, conj (v d) * v d = 1) :
    ∑ d, ‖v d‖ ^ 2 = 1 := by
  have he := congrArg re h
  simpa only [map_sum, RCLike.conj_mul, ← ofReal_pow, ofReal_re, one_re] using he

theorem unitRows.small {u : I → D → 𝕜} (hu : unitRows u) (i : I) : box 1 (u i) := by
  intro d
  have h : ‖u i d‖ ^ 2 ≤ 1 :=
    (single_le_sum (f:=fun e => ‖u i e‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ d)).trans_eq
      (energy _ (hu i))
  nlinarith

theorem scale_form (v x : D → 𝕜) (c : 𝕜) :
    form v (fun d => c * x d) = c * form v x := by
  simp only [form,mul_sum,mul_left_comm c]

theorem add_form (v x y : D → 𝕜) :
    form v (fun d => x d + y d) = form v x + form v y := by
  simp only [form,mul_add,sum_add_distrib]

theorem form_le {v x : D → 𝕜} {K : ℝ} (hv : box 1 v) (hx : box K x) :
    ‖form v x‖ ≤ Fintype.card D * K := by
  apply (norm_sum_le _ _).trans
  have h (d : D) : ‖v d * x d‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv d)).trans (hx d)
  simpa using (sum_le_sum (s:=univ) (fun d _ => h d))

theorem witness_aux (𝕜 D : Type) [RCLike 𝕜] [Fintype D] (s : Finset I) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : I → D → 𝕜, unitRows u →
      ∃ x, box K x ∧ ∀ i ∈ s, 1 ≤ ‖form (u i) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,le_rfl,fun _ _ => ⟨fun _ => 0,fun _ => by simp, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨K,hK,h⟩ := ih
    let C : ℝ := 2 * Fintype.card D + 1
    have hc : 0 ≤ C := by unfold C; positivity
    have hk : 0 ≤ K := by linarith
    refine ⟨C*K+2,by nlinarith,?_⟩
    intro u hu
    obtain ⟨x,hx,h0⟩ := h u hu
    let y := fun d => (C : 𝕜) * x d
    have hy : box (C*K) y := by
      intro d
      simp only [y,norm_mul,norm_ofReal,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hx d) hc
    have h1 (j) (hj : j ∈ s) : C ≤ ‖form (u j) y‖ := by
      unfold y
      rw [scale_form,norm_mul,norm_ofReal,abs_of_nonneg hc]
      exact le_mul_of_one_le_right hc (h0 j hj)
    by_cases hi : 1 ≤ ‖form (u i) y‖
    · refine ⟨y, fun d => by linarith [hy d], ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      · exact le_trans (by unfold C; simp) (h1 j hj)
    let z := fun d => (2 : 𝕜) * conj (u i d)
    have hz : box 2 z := by
      intro d
      simp only [z,norm_mul,norm_conj]
      norm_num
      linarith [hu.small i d]
    refine ⟨fun d => y d + z d,fun d => (norm_add_le _ _).trans (add_le_add (hy d) (hz d)),?_⟩
    intro j hj
    rw [add_form]
    rcases mem_insert.mp hj with rfl | hj
    · have he : form (u j) z = 2 := by
        unfold z
        rw [scale_form, show form (u j) (fun d => conj (u j d)) = 1 from
          (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (hu j),mul_one]
      rw [he]
      have hh := norm_sub_norm_le (2:𝕜) (-form (u j) y)
      rw [sub_neg_eq_add,add_comm,norm_neg] at hh
      norm_num at hh
      linarith
    · have hh := norm_sub_norm_le (form (u j) y) (-form (u j) z)
      rw [sub_neg_eq_add,norm_neg] at hh
      have hg := h1 j hj
      unfold C at hg
      linarith [form_le (hu.small j) hz]

end Modulus
