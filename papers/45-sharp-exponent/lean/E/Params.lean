module
public import E.Start
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace Expo
open Filter Topology
variable {q r t L : ℝ}

theorem size_three {F : Type} [Field F] [Fintype F] (odd : (2:F) ≠ 0) : 3 ≤ size F := by
  have g : 2 < Fintype.card F := Fintype.two_lt_card_iff.mpr
    ⟨0,1,2,zero_ne_one,odd.symm,fun h => one_ne_zero (α:=F) (by
      exact (add_left_cancel (show (1:F)+1=1+0 by rw [_root_.add_zero,one_add_one_eq_two,← h])))⟩
  unfold size
  exact_mod_cast (show 3 ≤ Fintype.card F from g)

theorem cap_small (hq : 3 ≤ q) {d : ℕ} (hd : 3 ≤ d) : cap q d ≤ 1/q := by
  have p : 0 < q := by linarith
  induction d,hd using Nat.le_induction with
  | base =>
    unfold cap
    push_cast
    field_simp
    nlinarith
  | succ d _ ih =>
    apply le_trans _ ih
    unfold cap
    rw [pow_succ,Nat.cast_succ]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (q-1))]

theorem params (hq : 3 ≤ q) (hl : 1/q<L) :
    ∃ r t : ℝ, 0<r ∧ r<1 ∧ 0<t ∧ t<1 ∧ 1/q+3*r ≤ L ∧ L*t ≤ r := by
  have p : 0 < 1/q := one_div_pos.mpr (by linarith)
  have g : 0 < L := p.trans hl
  let a := min (1/2) ((L-1/q)/3)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  have h1 : a ≤ 1/2 := min_le_left _ _
  have h2 : a ≤ (L-1/q)/3 := min_le_right _ _
  refine ⟨a,a/L,ha,by linarith,by positivity,(div_lt_one g).mpr (by linarith),
    by linarith,?_⟩
  exact le_of_eq (by field_simp)

theorem last_index (hq : 3 ≤ q) (hr : 0<r) (t : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ 2 / q^(K+1) + (1/t)*cap q (K+2) ≤ r := by
  have p : 1 < q := by linarith
  have a := tendsto_pow_const_div_const_pow_of_one_lt 0 p
  have b := tendsto_pow_const_div_const_pow_of_one_lt 1 p
  have c : Tendsto (fun d => cap q d) atTop (𝓝 0) := by
    simpa only [cap,pow_zero,pow_one,zero_mul,zero_add,add_div,mul_div_right_comm]
      using a.add (b.mul_const (q-1))
  have e : Tendsto (fun K : ℕ => 2 / q^(K+1) + (1/t)*cap q (K+2)) atTop (𝓝 0) := by
    have u := ((a.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
        ((c.comp (tendsto_add_atTop_nat 2)).const_mul (1/t))
    simpa only [Function.comp_def,pow_zero,mul_zero,zero_add,← mul_div_assoc,mul_one] using u
  obtain ⟨K,g,h⟩ := ((eventually_ge_atTop 1).and (e.eventually_lt_const hr)).exists
  exact ⟨K,g,h.le⟩

theorem early_small (hq : 3 ≤ q) (hl : 1/q<L) (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2*q^2/q^n ≤ r * L^(n-1) := by
  have p : 0 < q := by linarith
  have l : 0 < L := lt_trans (by positivity) hl
  have e := (tendsto_pow_const_div_const_pow_of_one_lt 2
    ((div_lt_iff₀' p).mp hl)).mul_const (q^2 * L)
  rw [zero_mul] at e
  filter_upwards [eventually_ge_atTop 1,e.eventually_lt_const hr] with n hn h
  have a : (n:ℝ)^2*q^2/q^n = (n^2/(q*L)^n * (q^2*L)) * L^(n-1) := by
    rw [mul_pow,show L^n = L^(n-1)*L by rw [← pow_succ,Nat.sub_add_cancel hn]]
    field_simp
  rw [a]
  exact mul_le_mul_of_nonneg_right h.le (by positivity)
