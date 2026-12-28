module
public import E.Charge

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

theorem strong_triangle (odd : (2:F) ≠ 0) (A : Arr F (n+2) n)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    triangle A a b c ≤ (1/size F)*kernel (bil A) + ind (Bad A) -
      (1/(4*size F)) * (kernel (bil A) * ind (¬Low (bil A))) := by
  by_cases e : Low (bil A)
  · rw [no (not_not.mpr e),mul_zero,mul_zero,sub_zero]
    simpa only [kernel,bil_ker] using triple_bound odd A ha hb hc
  rw [yes e,mul_one,triple_eq A ha hb hc,← show kernel (bil A) =
    av (fun v => ind (Bad (add v A))) by simp only [kernel,bil_ker]]
  apply (mul_le_mul_of_nonneg_left (pivot_gain odd (bilPolar A) (bilHollow A) e)
    (by exact av_nonneg fun _ => ind_nonneg _)).trans
  have p := size_pos F
  have h : kernel (bil A) * (3/(4*size F)) =
      1/size F * kernel (bil A) - 1/(4*size F) * kernel (bil A) := by field_simp;ring
  linarith [ind_nonneg (Bad A)]

def penalty (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  (1/size F)*beta F (n+2) (n+1) + beta F (n+2) n - (1/(4*size F))*highRate F n

theorem penalty_nonneg (F : Type) [Field F] [Fintype F] (n : ℕ) : 0 ≤ penalty F n := by
  have h : highRate F n ≤ beta F (n+2) (n+1) :=
    av_le fun _ => ind_mono And.left
  have p := size_pos F
  have b := beta_nonneg F (n+2) (n+1)
  unfold penalty
  field_simp
  nlinarith [mul_nonneg p.le (beta_nonneg F (n+2) n)]

theorem strong_three (odd : (2:F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    rate (tri (n:=n) a b c) ≤ penalty F n := by
  have u := av_le (fun A : Arr F (n+2) n => strong_triangle odd A ha hb hc)
  rw [av_sub,av_add,av_mul,av_mul] at u
  have e : av (fun A : Arr F (n+2) n => triangle A a b c) = rate (tri (n:=n) a b c) := by
    unfold triangle rate
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n+2)]
    apply av_eq
    intro x
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n+1)]
    apply av_eq
    intro y
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n)]
    simp only [three_terms]
  rw [e] at u
  apply u.trans
  rw [penalty,beta,av_cons,av_swap,beta,highRate,av_cons,av_swap (fun v A =>
    ind (Bad (add v A) ∧ ¬Low (deck (add v A) 0)))]
  simp only [kernel,bil_ker,ind_and,deck,cut_zero,av_rmul]
  exact le_rfl

theorem strong_rate (odd : (2:F) ≠ 0) (u : V F (n+3)) {δ : ℝ}
    (h : 2 < δ * ((n+3:ℕ):ℝ)) :
    rate u ≤ penalty F n + charge F (n+3) u δ := by
  by_cases b : thin u
  · apply le_add_of_nonneg_of_le (penalty_nonneg F n)
    by_cases g : u=0
    · rw [charge,yes g]
      exact le_trans (av_bound fun _ => score_le _)
        (le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (beta_nonneg _ _ _)))
    have m : few u δ := by
      unfold few weight
      rw [av_count,size,Fintype.card_fin,div_lt_iff₀ (by positivity)]
      exact lt_of_le_of_lt (by exact_mod_cast b) h
    rw [charge,no g,yes m,zero_add,one_mul]
    exact rate_single u g
  apply le_add_of_le_of_nonneg _ (charge_nonneg _ _)
  obtain ⟨e,a,b,c⟩ := triple_places u b
  rw [rate_perm u e]
  apply le_trans _ (strong_three (n:=n) odd a b c)
  apply erase_many
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => left; simp only [tri,add_succ,add_zero]
    | succ i =>
      cases i using Fin.cases with
      | zero => left; simp only [tri,add_succ,add_zero]
      | succ i => right; simp only [tri,add_succ,Pi.zero_apply]

theorem strict_ks (odd : (2:F) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, beta F (n+3) (n+2) ≤ penalty F n + 2/size F^(n+3) := by
  obtain ⟨δ,s⟩ := some_weight F
  filter_upwards [(tendsto_add_atTop_nat 3).eventually (charge_le odd s),
    (tendsto_add_atTop_nat 3).eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/δ)))] with n h g
  rw [← score_square,av_prepend,av_swap]
  apply (av_le fun u => strong_rate (n:=n) odd u ((div_lt_iff₀' s.1).mp g)).trans
  rw [av_add,av_const]
  exact add_le_add (le_refl _) h
