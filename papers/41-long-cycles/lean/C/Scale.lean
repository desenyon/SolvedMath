module
public import C.Constants

@[expose] public section
noncomputable section
namespace LongCycles
open Real Finset
variable {p : ℕ} {y : Fin p → ℝ} {m u v : ℝ}

def den (y : Fin p → ℝ) (u : ℝ) := ∏ i, (1+u*y i)
def amp (y : Fin p → ℝ) (u : ℝ) := (1+2*u) / den y u

theorem one_sum (s : Finset (Fin p)) (hy : ∀ i, 0 ≤ y i) :
    1 + ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1+y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hh := sum_nonneg (s := s) (fun j _ => hy j)
    nlinarith only [ih,mul_le_mul_of_nonneg_left ih (hy i),mul_nonneg (hy i) hh]

theorem den_ge (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) :
    1 + u * ∑ i, y i ≤ den y u := by
  rw [mul_sum]
  exact one_sum univ (fun i => mul_nonneg hu (hy i))

theorem den_pos (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) :
    0 < den y u := prod_pos fun i _ => by have := hy i; positivity

theorem amp_mono (hp : 7 ≤ p) (hm : 0 ≤ m) (hy : ∀ i, m ≤ y i)
    (hv : 0 ≤ v) (h : v ≤ u) (ht : (7+12*v)*m = 2) : amp y u ≤ amp y v := by
  have hu := hv.trans h
  have hh (i) := hm.trans (hy i)
  have h1 : 0 < 1+v*m := by positivity
  let a := (u-v)*m/(1+v*m)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr h) hm) h1.le
  have he (i : Fin p) : (1+a)*(1+v*y i) ≤ 1+u*y i := by
    unfold a
    have := hy i
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr this)]
  have h2 : (1+a)^p * den y v ≤ den y u := by
    have hl := prod_le_prod₀ (s := univ) (fun i _ => by have := hh i; positivity)
      (fun i _ => he i)
    simpa [prod_mul_distrib,den] using hl
  have h3 : 1+2*u ≤ (1+2*v)*(1+a)^p := by
    have hl : 1+7*a ≤ (1+a)^p :=
      (by nlinarith [show (7:ℝ) ≤ p by exact_mod_cast hp] : 1+7*a ≤ 1+(p:ℝ)*a).trans
        (one_add_mul_le_pow (by linarith) p)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+2*v))
    unfold a
    field_simp
    linarith only [congrArg (fun x => x*(u-v)) ht]
  rw [amp,amp,div_le_div_iff₀ (den_pos hh hu) (den_pos hh hv)]
  apply (mul_le_mul_of_nonneg_right h3 (den_pos hh hv).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem reduce (hp : 7 ≤ p) (hm : 0 ≤ m) (hy : ∀ i, m ≤ y i)
    (hs : (∑ i, y i) < 2) (hu : 0 ≤ u) :
    ∃ v : ℝ, 0 ≤ v ∧ (7+12*v)*m ≤ 2 ∧ amp y u ≤ amp y v := by
  by_cases h : (7+12*u)*m ≤ 2
  · exact ⟨u,hu,h,le_rfl⟩
  have h1 : 0 < m := hm.lt_of_ne (by intro h0; rw [← h0,mul_zero] at h; linarith)
  have h2 : 7*m ≤ 2 := by
    have h3 := sum_le_sum (s := univ) (fun i _ => hy i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
    nlinarith [show (7:ℝ) ≤ p by exact_mod_cast hp]
  let v := (2-7*m)/(12*m)
  have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by positivity)
  have ht : (7+12*v)*m = 2 := by unfold v; field_simp; ring
  have hl : v ≤ u := by unfold v; rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨v,hv,ht.le,amp_mono hp hm hy hv hl ht⟩

theorem amp_low (hy : ∀ i, 0 ≤ y i) (hs : (∑ i, y i) < 2)
    (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    amp y u * den y (1/8) ≤ 1.285 := by
  have he (i : Fin p) : 1+1/8*y i ≤ (1+u*y i)*exp ((1/8-u)*y i) := by
    have hi := hy i
    have h0 := mul_nonneg (sub_nonneg.mpr hu') hi
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp ((1/8-u)*y i)) (by positivity : 0 ≤ 1+u*y i))
    linarith only [mul_nonneg (mul_nonneg hu hi) h0]
  have h2 : den y (1/8) ≤ den y u * exp ((1/8-u)*∑ i, y i) := by
    rw [den,den,mul_sum,exp_sum,← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => by have := hy i; positivity) (fun i _ => he i)
  have h3 : (1+2*u) * exp ((1/8-u)*∑ i, y i) ≤ 1.285 := by
    apply le_trans _ quarter_bound
    have hk : 1+2*u ≤ exp (2*u) := by linarith [add_one_le_exp (2*u)]
    refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith
  rw [amp,div_mul_eq_mul_div,div_le_iff₀ (den_pos hy hu)]
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+2*u),
    mul_le_mul_of_nonneg_right h3 (den_pos hy hu).le]

theorem amp_le (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) :
    amp y u ≤ 1+2*u := by
  have h := den_ge hy hu
  have hd := sum_nonneg (s := univ) (fun i _ => hy i)
  exact div_le_self (by positivity) (by nlinarith)
