module
public import Spine.Converse

@[expose] public section
namespace Spine
open Real
variable {k d n : ℕ} {b : Bool} {t : ℝ}

theorem log_cut {D K R : ℝ} (hK : 0 < K) (hD : K ≤ D) (hR : 1 < R)
    (ht : 0 < t) (htu : t ≤ 1/12) (hl : 1 ≤ t^2*K)
    (ha : D*t ≤ R) (hb : R ≤ 2*D*t) :
    log (D/K) - 5*t ≤ (1-1/R)*log ((D-R)/K) := by
  have hd := hK.trans_le hD
  have hr : 0 < R := by linarith
  have he : R < D := by nlinarith
  have hp : 0 < D-R := by linarith
  have h₁ : log (D/(D-R)) ≤ 4*t := by
    apply (log_le_sub_one_of_pos (div_pos hd hp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right htu hr.le]
  have h₂ : log ((D-R)/K)/R ≤ t := by
    rw [div_le_iff₀ hr]
    apply (log_le_sub_one_of_pos (div_pos hp hK)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hK]
    linarith only [hr,hK,mul_le_mul_of_nonneg_left hl hd.le,
      mul_le_mul_of_nonneg_right ha (mul_nonneg ht.le hK.le)]
  rw [log_div hd.ne' hp.ne'] at h₁
  rw [log_div hp.ne' hK.ne'] at h₂
  rw [log_div hd.ne' hK.ne',log_div hp.ne' hK.ne']
  rw [div_eq_mul_inv] at h₂
  simp only [one_div]
  linarith

theorem threshold_lower (hk : 16 ≤ k) (hd : k ≤ d)
    (ht : 0 < t) (htu : t ≤ 1/12) (hl : 1 ≤ t^2*k)
    (hw : Can b (Fin (palette b k d)) k n) :
    log ((d:ℝ)/k) - 5*t ≤ (n:ℝ)/d := by
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (k:ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (0:ℝ) < d := by linarith
  have hh : 1 < (d:ℝ)*t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left hd' (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  let r := ⌈(d:ℝ)*t⌉₊
  have ha : (d:ℝ)*t ≤ r := Nat.le_ceil _
  have hb : (r:ℝ) ≤ 2*d*t := by linarith [show (r:ℝ)<d*t+1 from Nat.ceil_lt_add_one (by positivity)]
  have hr : (1:ℝ) < r := hh.trans_le ha
  have hr' : (r:ℝ) < d := by nlinarith
  exact (log_cut (by linarith) hd' hr ht htu hl ha hb).trans
    (necessary_log rfl (by exact_mod_cast hr') (by exact_mod_cast hr) (by omega) hw)
