module
public import M.Rows

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus Equiv
open scoped ComplexConjugate
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

theorem words_dot (V W : I → D → ℂ) :
    dot (word V) (word W) = ∏ i, dot (V i) (W i) := by
  simp only [dot,word,map_prod]
  rw [Fintype.prod_sum (κ:=fun _ => D)]
  exact sum_congr rfl fun _ _ => (prod_mul_distrib).symm

theorem projection (V : I → D → ℂ) {z : D → ℂ} (hz : normalized z) :
    (Fintype.card I).factorial * (∏ i, overlap (V i) z)^2 ≤
      (gram V).permanent.re := by
  let F := word V
  let W := fun _ : I => z
  let H := word W
  let n := Fintype.card (Perm I)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < n)
  have hi (σ : Perm I) (x : I → D) : H (x ∘ σ) = H x := Equiv.prod_comp σ (z ∘ x)
  have hh : dot H H = 1 := by
    unfold H
    rw [words_dot]
    exact prod_eq_one fun _ _ => hz
  have hf : dot (project id F) (project id F) = (n:ℂ) * (gram V).permanent := by
    rw [gram_sum]
    exact pull id F _ (fun t x => full_invariant F t x)
  have ha : dot (project id F) H = (n:ℂ) * dot F H :=
    pull id F H hi
  have hc := cs (project id F) H
  rw [overlap,ha,norm_mul,Complex.norm_natCast,hf,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,hh,Complex.one_re,sqrt_one,mul_one] at hc
  have he : ‖dot F H‖ = ∏ i, overlap (V i) z := by
    unfold F H
    rw [words_dot,norm_prod]
    rfl
  rw [he] at hc
  have h := pow_le_pow_left₀ (by exact mul_nonneg hn.le (prod_nonneg fun i _ => nn _ _)) hc 2
  rw [sq_sqrt (mul_nonneg hn.le (gram_real V).2)] at h
  rw [←Fintype.card_perm]
  exact le_of_mul_le_mul_left (by rw [←mul_assoc,←sq,←mul_pow];exact h) hn

theorem factorial_budget (n : ℕ) (h : 3 ≤ n) :
    (n:ℝ) * log n + n * (2/25:ℝ) ≤ 2 * log n.factorial := by
  induction n, h using Nat.le_induction with
  | base =>
    have e := one_sub_inv_le_log_of_pos (show (0:ℝ) < 6^2 / 3^3 by norm_num)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at e
    norm_num [Nat.factorial] at e ⊢
    linarith
  | succ k hk ih =>
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by linarith
    have he := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [log_div (by positivity) hp.ne'] at he
    have hg := mul_le_mul_of_nonneg_right he hp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hg
    have hc := log_le_log (by norm_num : (0:ℝ)<2^2)
      (show (2:ℝ)^2 ≤ k+1 by linarith)
    rw [log_pow] at hc
    have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul (by positivity) hf.ne']
    push_cast at hc
    linarith [log_two_gt_d9]

theorem bunch {V : I → D → ℂ} (hn : 3 ≤ Fintype.card I) {z : D → ℂ}
    (hz : normalized z) (ha : ∀ i, 99/100 ≤ overlap (V i) z) :
    (Fintype.card I:ℝ) * (log (Fintype.card I) + 1/50) ≤ 2 * log (gram V).permanent.re := by
  have he : (99/100:ℝ) ^ Fintype.card I ≤ ∏ i, overlap (V i) z := by
    rw [←card_univ,←prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ha i)
  have hf : 0 < ((Fintype.card I).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hh := log_le_log (by positivity)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hf.le).trans
      (projection V hz))
  rw [log_mul hf.ne' (by positivity),log_pow,log_pow] at hh
  push_cast at hh
  have hl : -(1:ℝ)/90 ≤ log (99/100) := by
    exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  linarith [factorial_budget _ hn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)),
    Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end Bases
