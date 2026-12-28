module
public import E.Scalar
public import E.Bound

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m : ℕ} (M : Mix F)

def co (A : Arr F (m+1) m) (i : Fin (m+1)) := pm (add (basisAt i) A)

omit [Fintype F] in
theorem co_feat (A : Arr F (m+1) m) (i) (r : Row (m+1) (m+1)) : feat A i r = co A i :=
  pm_rows _ (Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective))

omit [Fintype F] in
theorem co_hits (A : Arr F (m+1) m) : hits (co A) = hits (feat A) := by
  have e (i j) : feat A i = feat A j ↔ co A i = co A j := by
    refine ⟨fun h => ?_,fun h => funext fun r => by rw [co_feat,co_feat,h]⟩
    exact congrFun h (Embedding.refl _)
  simp only [hits,e]

omit [Fintype F] in
theorem co_lin (A : Arr F (m+1) m) (x) : lin (co A) x = pm (add x A) := by
  have h := congrFun (lin_out A x) (Embedding.refl _)
  simp only [lin,Finset.sum_apply,Pi.smul_apply,co_feat] at h
  exact h

theorem square_cost (A : Arr F (m+1) m) (p : Fin (m+1) → Dist F)
    (hp : ∀ i, Allowed M (p i)) (z : F) (hl : 16 ≤ M.t * ((m+1:ℕ):ℝ)) :
    ((m+1:ℕ):ℝ)^2 * |pr (joint p) (fun x => pm (add x A) = z) - 1/size F| ≤
      (1-gap M.t 0)*(hits (feat A) - ((m+1:ℕ):ℝ)^2/size F) +
      gap M.t 0 * (((m+1:ℕ):ℝ)^2 * ind (Bad A)) +
      ((m+1:ℕ):ℝ)^2 * remErr M.t ((m+1:ℕ):ℝ) := by
  have r : size (Fin (m+1)) = ((m+1:ℕ):ℝ) := by simp [size]
  by_cases h : Bad A
  · have a : hits (feat A) = ((m+1:ℕ):ℝ)^2 := by
      have f (i : Fin (m+1)) : feat A i = 0 := (out_bad A _).mpr (h.cons _)
      simp [hits,f,pow_two]
      ring
    have q : 2 ≤ size F := by unfold size; exact_mod_cast Fintype.one_lt_card (α:=F)
    have b : 1/size F ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) q
    have u : |pr (joint p) (fun x => pm (add x A) = z) - 1/size F| ≤ 1 - 1/size F :=
      abs_le.mpr ⟨by linarith [pr_nonneg (joint p) (fun x => pm (add x A) = z)],
        by linarith [pr_le (joint p) (fun x => pm (add x A) = z)]⟩
    rw [yes h,a,mul_one]
    apply le_add_of_le_of_nonneg _ (by unfold remErr; positivity)
    apply (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans
    have pos := size_pos F
    have d := gap_pos M 0
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ gap M.t 0 * ((m+1:ℕ):ℝ)^2 * (size F)⁻¹ by positivity]
  have s : 1 ≤ supportN (co A) := by
    obtain ⟨i,t,w⟩ := active h (Nat.lt_succ_self _)
    rw [co_feat] at w
    exact (yes w).symm.le.trans
      (single_le_sum (f:=fun j => ind (co A j ≠ 0)) (fun _ _ => ind_nonneg _) (mem_univ i))
  rw [no h,mul_zero,mul_zero,_root_.add_zero]
  simpa only [r,co_lin,co_hits] using scalar_cost M p hp (co A) z (by rw [r]; exact hl) s
