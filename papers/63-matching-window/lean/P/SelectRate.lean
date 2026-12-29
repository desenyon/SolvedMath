module
public import P.Select

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset
open scoped Classical

def fog (x : ℝ) := 1/x^2
def holdRate (l x s : ℝ) := 1/(1+l*(1-1/x)^2*s)
def fuseFrac (l x s : ℝ) := (1-fog x)*holdRate l x s
def birth (l x s : ℝ) := (1-fog x)*(1-holdRate l x s)

structure Pace (l x s h : ℝ) : Prop where
  xp : 1000 ≤ x
  lp : 0 < l
  sp : 0 < s
  hp : 128 ≤ h
  ample : 256 ≤ l*s*h

namespace Pace
variable {l x s h : ℝ}

theorem bound (a : Pace l x s h) :
    0 ≤ fog x ∧ fog x ≤ 1/2 ∧ 1/2 ≤ (1-1/x)^2 ∧ (1-1/x)^2 ≤ 1 := by
  have t : 0 < x := by linarith [a.xp]
  have u : 1/x ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) a.xp
  have p := one_div_pos.mpr t
  unfold fog
  exact ⟨by positivity,by rw [div_le_iff₀ (by positivity)];nlinarith [a.xp],
    by nlinarith,by nlinarith⟩

theorem range (a : Pace l x s h) :
    0 ≤ holdRate l x s ∧ holdRate l x s ≤ 1 ∧
    exp (-(l*(1-1/x)^2)*s) ≤ holdRate l x s := by
  have := a.lp
  have := a.sp
  unfold holdRate
  refine ⟨by positivity,div_le_self zero_le_one (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [add_one_le_exp (l*(1-1/x)^2*s)])

theorem equality (l x s : ℝ) : fuseFrac l x s + fog x + birth l x s = 1 := by
  unfold fuseFrac birth;ring

theorem offers (a : Pace l x s h) :
    0 ≤ fuseFrac l x s ∧ fuseFrac l x s ≤ 1 ∧
    16/h ≤ birth l x s ∧ birth l x s ≤ 1 := by
  obtain ⟨p,q,t,_⟩ := a.bound
  obtain ⟨g,u,_⟩ := a.range
  have np : 0 < h := by linarith [a.hp]
  have nn : 1/2 ≤ 1-fog x := by linarith
  have m : 0 ≤ fuseFrac l x s := mul_nonneg (by linarith) g
  have j : 0 ≤ birth l x s := mul_nonneg (by linarith) (sub_nonneg.mpr u)
  refine ⟨m,by linarith [equality l x s],?_,by linarith [equality l x s]⟩
  unfold birth
  apply le_trans _ (mul_le_mul_of_nonneg_right nn (sub_nonneg.mpr u))
  by_cases o : holdRate l x s ≤ 1/2
  · rw [div_le_iff₀ np]
    nlinarith [a.hp]
  have l1 := a.lp
  have s1 := a.sp
  have e : 1-holdRate l x s = holdRate l x s*(l*(1-1/x)^2*s) := by
    rw [holdRate];field_simp;ring
  rw [e,div_le_iff₀ np]
  have b := mul_le_mul (le_of_not_ge o) t (by norm_num) g
  linarith only [mul_le_mul b a.ample (by norm_num)
    (mul_nonneg g (sq_nonneg _))]
