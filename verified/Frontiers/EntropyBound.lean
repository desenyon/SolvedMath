import Frontiers.Wallis
import Frontiers.Profiles

/-! From the binary integral estimate to the graph entropy theorem.
Pauling.lean discharges the integral hypothesis for every eligible graph. -/
noncomputable section
namespace Ice
open Finset Real Stars Filter Topology
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Host V E)

def loss (d C : ℝ) := (log d + C)/d
def H := (Fintype.card V : ℝ) / ∑ v, 1 / D G v

def IntegralBound (C : ℝ) := Torus.orientIntegral G ≤
  exp (∑ v, loss (D G v) C) * ∏ v, gaussian (D G v)

theorem entropy_of_integral (he : evenDegrees G) (hd : ∀ v, 0 < degree G v)
    (C : ℝ) (h : IntegralBound G C) :
    rho G - estimate G ≤ (∑ v, loss (D G v) (C + 1/2)) / Fintype.card V := by
  have z := log_le_log (positive G he) ((Torus.orientation_integral G he).trans h)
  have a (v) : 0 < gaussian (D G v) := by
    have := hd v;unfold gaussian D;positivity
  rw [log_mul (exp_pos _).ne' (prod_pos (fun v _ => a v)).ne',log_exp,
    Real.log_prod _ _ (fun v _ => (a v).ne')] at z
  rw [entropy_identity G he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sub_le_sub z (le_refl _)).trans ?_
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum;intro i _
  have b := central_lower _ (hd i) (he i)
  unfold loss D
  rw [← add_assoc,add_div (log _ + C)]
  linarith

variable [Nonempty V]
omit [DecidableEq E] in
lemma harmonic_pos (hd : ∀ v, 0 < degree G v) : 0 < H G := by
  have b : 0 < ∑ v, 1 / D G v := by
    apply sum_pos _ univ_nonempty
    intro i _;have := hd i;unfold D;positivity
  unfold H;positivity

omit [DecidableEq E] in
theorem harmonic_bound (hd : ∀ v, 0 < degree G v) (C : ℝ) :
    (∑ v, loss (D G v) C)/Fintype.card V ≤ loss (H G) C := by
  have h : ∑ v, 1 / D G v = (Fintype.card V:ℝ) / H G := by
    rw [H,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  have d (v) : 1 ≤ D G v := by unfold D;exact_mod_cast (show 1 ≤ degree G v from hd v)
  have z := harmonic (D G) d (H G) (harmonic_pos G hd) h
  have dec (x : ℝ) : loss x C = w x / x + (C-1)*(1/x) := by unfold loss w;ring
  simp_rw [dec]
  rw [sum_add_distrib,← mul_sum,h,div_le_iff₀ (by positivity)]
  exact (add_le_add z (le_refl _)).trans_eq (by ring)

theorem pauling_of_integral (he : evenDegrees G) (hd : ∀ v, 0 < degree G v)
    (C : ℝ) (h : IntegralBound G C) :
    0 ≤ rho G - estimate G ∧
    rho G - estimate G ≤ (∑ v, loss (D G v) (C+1/2)) / Fintype.card V ∧
    (∑ v, loss (D G v) (C+1/2)) / Fintype.card V ≤ loss (H G) (C+1/2) :=
  ⟨sub_nonneg.mpr (entropy_lower G he),entropy_of_integral G he hd C h,harmonic_bound G hd _⟩

theorem limit_of_integrals {W J : ℕ → Type} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    [∀ n, DecidableEq (W n)] [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (A : ∀ n, Host (W n) (J n)) (he : ∀ n, evenDegrees (A n))
    (hd : ∀ n v, 0 < degree (A n) v) (C : ℝ) (h : ∀ n, IntegralBound (A n) C)
    (hg : Tendsto (fun n => H (A n)) atTop atTop) :
    Tendsto (fun n => rho (A n) - estimate (A n)) atTop (𝓝 0) := by
  have b (n) := pauling_of_integral (A n) (he n) (hd n) C (h n)
  have l : Tendsto (fun z : ℝ => loss z (C+1/2)) atTop (𝓝 0) := by
    have a := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have d := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [loss,add_div,one_mul,add_zero,pow_zero,pow_one,mul_zero,zero_add,
      ← mul_div_assoc,mul_one] using d.add (a.const_mul (C+1/2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (l.comp hg) (fun n => (b n).1) (fun n => (b n).2.1.trans (b n).2.2)
end Ice
