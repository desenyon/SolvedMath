module
public import Spine.Stars

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace Spine
open Finset Real
variable {X D I : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {p t : ℝ}

noncomputable def score (B : Finset D) (t : ℝ) (d : D) := if d ∈ B then exp t else 1

omit [Fintype D] in
theorem score_pos (B : Finset D) (t : ℝ) (d : D) : 0 < score B t d := by
  unfold score
  split <;> positivity

theorem score_bound {B : Finset D} (h : (#B:ℝ) ≤ p * Fintype.card D)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (∑ d, score B t d) ≤ (Fintype.card D:ℝ) * exp (p * (t / (1-t))) := by
  have he : (∑ d, score B t d) = (Fintype.card D:ℝ) + #B * (exp t-1) := by
    have hh : ∀ d, score B t d = 1 + if d ∈ B then exp t - 1 else 0 := by
      intro d; unfold score; split <;> ring
    simp_rw [hh]
    rw [sum_add_distrib,← sum_filter]
    simp; ring
  rw [he]
  have h1 : exp t - 1 ≤ t / (1-t) := by
    have h2 := exp_bound_div_one_sub_of_interval ht ht'
    rw [show t/(1-t) = 1/(1-t)-1 by field_simp; ring]
    linarith
  have hp : 0 ≤ t/(1-t) := div_nonneg ht (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg #B),
    mul_le_mul_of_nonneg_right h hp,
    mul_le_mul_of_nonneg_left (add_one_le_exp (p*(t/(1-t)))) (Nat.cast_nonneg (Fintype.card D))]

def hits (B : X → Finset D) (S : Finset X) (u : X → D) :=
  S.filter fun x => u x ∈ B x

theorem moment_bound (B : X → Finset D) (S : Finset X)
    (h : ∀ x, (#(B x):ℝ) ≤ p * Fintype.card D)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (∑ u : X → D, exp (t * #(hits B S u))) ≤
      (Fintype.card (X → D):ℝ) * exp (#S * (p * (t / (1-t)))) := by
  let f := fun x d => if x ∈ S then score (B x) t d else (1:ℝ)
  have he (u : X → D) : exp (t * #(hits B S u)) = ∏ x, f x (u x) := by
    unfold f
    rw [prod_ite_mem,univ_inter]
    have hs : (∏ x ∈ S, score (B x) t (u x)) = ∏ _ ∈ hits B S u, exp t := by
      rw [hits,prod_filter]
      rfl
    rw [hs,prod_const,mul_comm,exp_nat_mul]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  calc
    _ ≤ ∏ x : X, ((Fintype.card D:ℝ) *
        if x ∈ S then exp (p * (t / (1-t))) else 1) := by
      apply prod_le_prod₀
      · intro x _
        apply sum_nonneg
        intro d _
        dsimp only [f]
        split
        · exact (score_pos ..).le
        · norm_num
      intro x _
      by_cases hx : x ∈ S
      · simpa only [f,hx,ite_true] using score_bound (h x) ht ht'
      simp [f,hx]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,prod_ite_mem,univ_inter,
        prod_const,exp_nat_mul,Fintype.card_fun,Nat.cast_pow]

omit [DecidableEq D] in
theorem simultaneous [Fintype I] [Nonempty D] (F : I → (X → D) → ℝ)
    (hn : ∀ i u, 0 ≤ F i u) {a b : ℝ}
    (hs : ∀ i, (∑ u, F i u) ≤ Fintype.card (X → D) * a)
    (hb : Fintype.card I * a < b) :
    ∃ u, ∀ i, F i u < b := by
  by_contra! h
  have hh : ∀ u, b ≤ ∑ i, F i u := by
    intro u
    obtain ⟨i,hi⟩ := h u
    exact hi.trans (single_le_sum (fun j _ => hn j u) (mem_univ i))
  have hh' := sum_le_sum (s:=univ) (fun u _ => hh u)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at hh'
  have hf := hh'.trans (sum_le_sum (fun i _ => hs i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hf
  have hd : (0:ℝ) < Fintype.card (X → D) := by exact_mod_cast Fintype.card_pos
  linarith only [hf,mul_lt_mul_of_pos_left hb hd]
