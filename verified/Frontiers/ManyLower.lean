import Frontiers.Distinct
import Mathlib.Data.Nat.Sqrt
/-! A lower bound for growing palettes. The loss is logarithmic in the palette
size and independent of the cap. -/
noncomputable section
namespace Cube
open Real Palette Stirling
open scoped Nat

lemma choose_scale {s q : ℕ} (hq : 0 < q) (hs : s ≤ q) :
    (√(q:ℝ))^s / (s !:ℝ) * (((q:ℝ)-s)/q)^s ≤ distinctTerm q s := by
  have a : ((q:ℝ)-s)^s ≤ (s !:ℝ) * (q.choose s:ℝ) := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast ((Nat.pow_le_pow_left (show q-s ≤ q+1-s by omega) s).trans
      (Nat.pow_sub_le_descFactorial q s)).trans_eq (Nat.descFactorial_eq_factorial_mul_choose q s)
  rw [distinctTerm,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have z : (√(q:ℝ))^s * (√(q:ℝ))^s = (q:ℝ)^s := by
    rw [← mul_pow,← sq,sq_sqrt (by positivity)]
  calc
    _ = ((q:ℝ)-s)^s * (q:ℝ)^s := by rw [← z];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (q:ℝ)^s)).trans_eq (by ring)

def logLoss (q : ℕ) := 4 + log (√π) + 1/2 * log (2*(q:ℝ))

lemma sqrt_gain {q : ℕ} (hq : 4 ≤ q) :
    √(q:ℝ) - logLoss q ≤ log (distinctTerm q (Nat.sqrt q)) := by
  let s := Nat.sqrt q
  have h : 2 ≤ s := Nat.le_sqrt.mpr hq
  have hs : s ≤ q := Nat.sqrt_le_self q
  have sq : s*s ≤ q := Nat.sqrt_le q
  have a : 2*s ≤ q := (Nat.mul_le_mul_right s h).trans sq
  have p : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have u : 1 ≤ (s:ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have v : 0 < (s:ℝ) := by linarith
  have f : 0 < (q:ℝ)-s := by rw [sub_pos];exact_mod_cast (by omega : s < q)
  have w : (s:ℝ)^2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  have rr : √(q:ℝ) < s+1 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' q
  have t := choose_scale (by omega : 0 < q) hs
  refine le_trans ?_ (log_le_log (by positivity) t)
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),log_pow]
  have r := (show (s:ℝ) ≤ √(q:ℝ) from Real.le_sqrt_of_sq_le w)
  have b := mul_le_mul_of_nonneg_left (log_le_log v r) v.le
  have c := retained (by omega : 0 < q) a
  have e : -2 ≤ -2*(s:ℝ)^2/q := by rw [le_div_iff₀ p];linarith
  have g := (stirling_error (by omega : 0 < s)).2
  rw [log_stirlingSeq_formula,log_div v.ne' (exp_pos _).ne',log_exp] at g
  have l : 1/(s:ℝ) ≤ 1 := (div_le_one v).mpr u
  have m : log (2*(s:ℝ)) ≤ log (2*(q:ℝ)) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num))
  unfold logLoss
  linarith only [rr,b,c,e,g,l,m]

theorem many_lower (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] {k : ℕ}
    (hq : 4 ≤ Fintype.card C) (hk : 0 < k) :
    let q := Fintype.card C
    log (center q k) + √(q:ℝ) - logLoss q ≤ log (B C k) := by
  let q := Fintype.card C
  have a : 0 < distinctTerm q (Nat.sqrt q) := by
    have b := Nat.choose_pos (Nat.sqrt_le_self q)
    have p : 0 < q := by unfold q;omega
    unfold distinctTerm;positivity
  have h := log_le_log (mul_pos a (center_pos Fintype.card_pos))
    (distinct_lower C hk (Nat.sqrt_le_self q))
  rw [log_mul a.ne' (center_pos Fintype.card_pos).ne'] at h
  dsimp only
  unfold q at h
  linarith only [h,sqrt_gain hq]
end Cube
