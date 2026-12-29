module
public import P.MiddleDrop

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {D : Data} {B n s : ℝ}

def move (D : Data) (n s a b c : ℝ) :=
  (1-D.Bstep n s)*a+D.Bstep n s*b+16/n*(c-b)

def errors (D : Data) (B n : ℝ) := (1000+1200*B)*D.leak n + 2/D.C*D.u+D.t

theorem costs (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (bp : 0 ≤ B) :
    D.A n s*(2*((102+64*B)*D.leak n)) + D.mist n*((32+60*B)*D.l) +
      16/n*((25+60*B)/(D.l*n)) + 48/n^2 ≤ (1000+1200*B)*D.leak n := by
  have p := z.np r
  have y := z.leak_pos r
  have a := mul_le_mul_of_nonneg_right (A_range r z sp).2
    (show 0 ≤ 2*((102+64*B)*D.leak n) by positivity)
  have b : D.mist n * D.l = D.leak n := by rw [mist,leak];ring
  have f : 1/n^2 ≤ D.leak n := by rw [leak];have := r.lp;field_simp;linarith [r.small]
  have g := z.leak_eq r
  have t := congrArg (B*·) b
  have u := congrArg (B*·) g
  simp only [div_eq_mul_inv] at g f u ⊢
  linarith only [a,b,t,g,f,u,y,mul_nonneg bp y.le]

theorem settle {A J Q a b c f g v x t y : ℝ} (r : Ready D)
    (z : Room D n) (sp : 1 ≤ s) (bp : 0 ≤ B)
    (m1 : f ≤ a+J+Q+2*((102+64*B)*D.leak n))
    (m2 : g ≤ a+J+Q+(32+60*B)*D.l)
    (m3 : v ≤ b+J+Q)
    (m4 : x ≤ 16/n*(c+J+Q+(25+60*B)/(D.l*n))+48/n^2)
    (pay : Q+t ≤ y+2/D.C*D.u)
    (step : A+y ≤ D.A n s*f + D.mist n*g + (D.Bstep n s-16/n)*v + t + x + D.t) :
    A ≤ move D n s a b c + J + errors D B n := by
  have h := mul_le_mul_of_nonneg_left m1 (A_range r z sp).1
  have i := mul_le_mul_of_nonneg_left m2 (mist_range r z).1
  have j := mul_le_mul_of_nonneg_left m3 (sub_nonneg.mpr (B_range r z sp).1)
  have y1 := congrArg (fun p => p*(a+J+Q)) (total_prob D n s)
  unfold move errors
  linarith only [h,i,j,y1,m4,pay,step,costs r z sp bp]
