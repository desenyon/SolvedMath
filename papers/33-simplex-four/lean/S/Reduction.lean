module
public import S.Warp
public import S.Generating

@[expose] public section
noncomputable section
namespace Four
open Real Set

def radicand (y p u : ℝ) :=
  (1-y/2)*(1-u)*√(1-p*u)+(y/2)*(1+(1-2*p)*u)
def term (y p u : ℝ) := (√(radicand y p u))⁻¹

theorem small_pos {p u : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hu : small u) : 0 < 1-p*u := by
  linarith [mul_le_of_le_one_left hu.1 hp.2,hu.2]

theorem radicand_pos {y p u : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hu : small u) : 0 < radicand y p u := by
  unfold radicand
  exact convex_pos (a:=(1-u)*√(1-p*u)) (b:=1+(1-2*p)*u) (p:=y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (mul_pos (by linarith [hu.2]) (sqrt_pos.mpr (small_pos hp hu)))
    (by linarith [mul_le_of_le_one_left hu.1 hp.2,hu.1,hu.2]) |>.trans_eq (by ring)

theorem radicand_change {a p u : ℝ} (ha : 0 < a)
    (he : (1-u)*a^2=√(1-p*u)) (hn : 0 ≤ 1-p*u) (x : ℝ) :
    disc (high (warp a x)) p u * wd a x^2 = a^2*radicand (sin x^2) p u := by
  have hd := (wd_pos ha x).ne'
  have e : (1-p*u)=(1-u)^2*a^4 := by rw [show (1-u)^2*a^4=((1-u)*a^2)^2 by ring,he,sq_sqrt hn]
  rw [high_warp ha,radicand,←he,←split_mul]
  calc
    _ = (1-p*u)*low x^2+2*(1+(1-2*p)*u)*low x*high x*a^2+
        (1-u)^2*a^4*high x^2 := by
      unfold disc lin
      field_simp
      unfold wd
      ring
    _ = _ := by
      rw [e]
      have h2 : (low x+high x)^2=1 := by rw [split_add];norm_num
      linear_combination (1-u)^2*a^4*h2

theorem term_change {p u : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hu : small u) :
    (mean fun x => ker (high x) p u) = mean fun x => term (sin x^2) p u := by
  have ht : 0 < 1-u := by linarith [hu.2]
  have hs := small_pos hp hu
  let a := √(√(1-p*u)/(1-u))
  have ha : 0 < a := by unfold a; positivity
  have he : (1-u)*a^2=√(1-p*u) := by
    unfold a
    rw [sq_sqrt (by positivity)]
    field_simp
  have hc : Continuous (fun x => ker (high x) p u) := by
    unfold ker
    apply Continuous.inv₀
    · unfold disc lin;fun_prop
    · exact fun x => (sqrt_pos.mpr (disc_pos hu (high_mem x) hp)).ne'
  rw [mean_warp ha _ hc]
  congr 1
  funext x
  have h := congrArg Real.sqrt (radicand_change ha he hs.le x)
  rw [sqrt_mul' _ (sq_nonneg _),sqrt_sq (wd_pos ha x).le,sqrt_mul (sq_nonneg _),
    sqrt_sq ha.le] at h
  unfold ker term
  rw [div_eq_mul_inv,mul_left_comm,←mul_inv,h,mul_inv,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
end Four
