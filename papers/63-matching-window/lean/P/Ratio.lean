module
public import P.Center

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {D : Data} {x y N J T : ℝ}

theorem ratio_move (h : 100 ≤ x) (a : 0 ≤ N) (j : 0 ≤ J) (b : J ≤ x)
    (l : 0 ≤ T) (t : T ≤ 2) :
    let u := N*(J-T)/(x-1)^2-N*J/x^2
    u ≤ N/(x-1)^2*(2*J/x-T) ∧ u^2 ≤ 64*(N/x^2)^2 := by
  have o : 0 < x := by linarith
  have p : 0 < x-1 := by linarith
  have r : N/(x-1)^2 ≤ 4*(N/x^2) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (show x^2 ≤ 4*(x-1)^2 by nlinarith) a]
  have z : N*J/x^2 ≤ N*J/(x-1)^2 := by gcongr;linarith
  have d : N*(J-T)/(x-1)^2-N*J/x^2 ≤ N/(x-1)^2*(2*J/x-T) := by
    field_simp
    linarith only [mul_nonneg a j]
  refine ⟨d,?_⟩
  have e : 2*J/x-T ≤ 2 := by rw [sub_le_iff_le_add,div_le_iff₀ o];nlinarith
  have v := mul_le_mul_of_nonneg_right t (show 0 ≤ N/(x-1)^2 by positivity)
  have u := d.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have g : |N*(J-T)/(x-1)^2-N*J/x^2| ≤ 8*(N/x^2) := by
    apply abs_le.mpr
    constructor
    · simp only [div_eq_mul_inv] at z v r ⊢
      linarith only [z,v,r]
    linarith only [u,r]
  have k := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at k
  linarith only [k]

theorem ratio_noise (r : Ready D) (z : Room D x) : (D.N/x^2)^2 ≤ D.leak x := by
  have l := r.lp
  have o := z.np r
  have g : D.l*D.N^2 ≤ x^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos l)
    rw [show D.l^2*(D.l*D.N^2) = D.l*(D.l*D.N)^2 by ring,r.eq,← mul_pow]
    nlinarith only [r.slow,z.lower r,sq_nonneg (D.l*x-1)]
  rw [leak];field_simp;linarith only [g]

theorem ratio_shrink (h : 100 ≤ x) (a : x-3 ≤ y) (b : y ≤ x)
    (p : 0 ≤ N) (j : T ≤ J) (q : N*J/x^2 ≤ 2) :
    N*T/y^2 ≤ N*J/x^2 + 20/x := by
  have o : 0 < x := by linarith
  have t : 0 < y := by linarith
  rw [div_le_iff₀ (by positivity)] at q
  have u : x^2-y^2 ≤ 6*x := by nlinarith [sq_nonneg (x-y)]
  have v : 0 ≤ x^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ t.le b _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j p) (sq_nonneg x),
    mul_le_mul_of_nonneg_right q v,mul_le_mul_of_nonneg_left u (sq_nonneg x),
    mul_le_mul_of_nonneg_left (show 12*x^2 ≤ 20*y^2 by nlinarith) o.le]
