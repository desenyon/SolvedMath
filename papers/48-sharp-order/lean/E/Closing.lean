module
public import E.Barrier

@[expose] public section
noncomputable section
namespace Expo.Bounds
variable {q r c δ M : ℝ} {K d L m n : ℕ}
variable (g : Bounds q c δ r M K L)
include g

theorem wall_start {x y z : ℝ}
    (hx : x≤wall r M K (n+2) 1) (hy : y≤wall r M K (n+1) 2)
    (hz : z≤wall r M K n 2) :
    (1-c)*x + (q+1)*y + q*z + q*(n+6:ℝ) ≤ wall r M K (n+3) 1 := by
  let W := wall r M K (n+3) 1
  have h : 0≤W := g.wall_nonneg _ _
  have a := hx.trans (g.wall_mon (show n+2≤n+3 by omega) le_rfl)
  have b : y ≤ r*W := by
    unfold W
    rw [← wall_fall _ 1 (by have := g.hk; omega)]
    exact hy.trans (g.wall_mon (by omega) le_rfl)
  have e : z ≤ r*W := by
    unfold W
    rw [← wall_fall _ 1 (by have := g.hk; omega)]
    exact hz.trans (g.wall_mon (by omega) le_rfl)
  have p : 0 < q := by linarith [g.hq]
  have f : q*((n:ℝ)+6) ≤ c/2*W := by
    have t := (div_le_iff₀ g.hc).mp (g.pay.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.hr.le g.ru
        (min_le_left K 1)) g.hm.le))
    have u := mul_le_mul_of_nonneg_right t (show 0≤(n:ℝ)+3 by positivity)
    unfold W wall
    push_cast
    linarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) n)]
  change _ ≤ W
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr g.cu.le),
    mul_le_mul_of_nonneg_left b (by positivity : 0≤q+1),mul_le_mul_of_nonneg_left e p.le,
    f,mul_le_mul_of_nonneg_right g.tight h]

theorem bulk_ge : q ≤ bulk q := by
  unfold bulk
  nlinarith [g.hq]

theorem small_ratio {x W : ℝ} (hx : r^2*x≤W) (p : 0≤x) (b : L<m+2) :
    bulk q * (x / ((m:ℝ)+2)) ≤ W / 20 := by
  have l := g.wide (m+2) b
  push_cast at l
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l p,
    mul_le_mul_of_nonneg_right hx (show 0≤(m:ℝ)+2 by positivity)]

theorem wall_mid {x y z : ℝ} (bd : d<K) (b : L<m+2)
    (hx : x ≤ wall r M K m (d+1)) (hy : y ≤ wall r M K (m+1) d)
    (hz : z ≤ wall r M K (m+2) (d-1)) (p : 0 ≤ z) :
    q*x + 7/9*y + q*(z/((m:ℝ)+2)) ≤ wall r M K (m+2) d := by
  let W := wall r M K (m+2) d
  have w : 0≤W := g.wall_nonneg _ _
  have a : x≤r*W := (hx.trans (g.wall_mon (show m≤m+2 by omega) le_rfl)).trans_eq
    (wall_fall (m+2) d bd)
  have u : y≤W := hy.trans (g.wall_mon (by omega) le_rfl)
  have v := g.small_ratio ((mul_le_mul_of_nonneg_left hz (sq_nonneg r)).trans
    (g.wall_back _ d _ (by omega))) p b
  have t : 0≤q := by linarith [g.hq]
  have e := mul_le_mul_of_nonneg_right g.bulk_ge (show 0≤z/((m:ℝ)+2) by positivity)
  linarith only [w,u,mul_le_mul_of_nonneg_left a t,
    mul_le_mul_of_nonneg_right g.middle w,e.trans v]

theorem wall_tail {x y z w : ℝ} (bd : K≤d) (b : L<m+2)
    (hx : x≤wall r M K (m+1) (d-2)) (hy : y≤wall r M K m d)
    (hz : z≤wall r M K (m+1) (d-1)) (hw : w≤wall r M K (m+2) (d-2)) (p : 0≤w)
    (steps : cutoff q δ d + bulk q * cap q d ≤ r^2/20) :
    ((m:ℝ)+2) * (2*q^2) + cutoff q δ d * x + 4/5*y +
      bulk q * (cap q d * z + w/((m:ℝ)+2)) ≤ wall r M K (m+2) d := by
  let W := wall r M K (m+2) d
  let V := wall r M K (m+2) (d-2)
  have ww : 0≤W := g.wall_nonneg _ _
  have a : y≤W := hy.trans (g.wall_mon (by omega) le_rfl)
  have t : x≤V := hx.trans (g.wall_mon (by omega) le_rfl)
  have u : z≤V := hz.trans (g.wall_mon (by omega) (by omega))
  have l : 0≤V := g.wall_nonneg _ _
  have j : r^2 * V ≤ W := g.wall_back _ _ _ (by omega)
  have q0 : 0<q := by linarith [g.hq]
  have k : 0 ≤ cutoff q δ d := by have := g.hd; unfold cutoff; positivity
  have s := mul_nonneg (q0.le.trans g.bulk_ge) (cap_nonneg (by linarith [g.hq]) d)
  have f := g.small_ratio ((mul_le_mul_of_nonneg_left hw (sq_nonneg r)).trans j) p b
  have pay : (m+2:ℝ)*(2*q^2) ≤ W/20 := by
    unfold W wall
    rw [min_eq_left bd,Nat.cast_add,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right g.pay2 (show 0≤(m:ℝ)+2 by positivity)]
  change _ ≤ W
  linarith only [a,ww,pay,mul_le_mul_of_nonneg_right steps l,j,f,
    mul_le_mul_of_nonneg_left t k,mul_le_mul_of_nonneg_left u s]
