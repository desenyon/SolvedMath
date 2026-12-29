module
public import E.Data

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {n s : ℝ}

def ratio (D : Data) (n s : ℝ) := D.R*n^2/(D.N*s)
def root (D : Data) (n s : ℝ) := √(√(D.ratio n s))
def stayAt (D : Data) (n s : ℝ) := stay D.l D.c (D.l*n) s (D.root n s)

theorem ratio_pos (r : Ready D) (n0 : 0 < n) (s0 : 0 < s) : 0 < D.ratio n s :=
  div_pos (mul_pos r.Rp (sq_pos_of_pos n0)) (mul_pos r.Np s0)
theorem root_pos (r : Ready D) (n0 : 0 < n) (s0 : 0 < s) : 0 < D.root n s :=
  sqrt_pos.mpr (sqrt_pos.mpr (ratio_pos r n0 s0))
theorem root_pow (r : Ready D) (n0 : 0 < n) (s0 : 0 < s) :
    (D.root n s)^4 = D.ratio n s := by
  rw [root,show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (ratio_pos r n0 s0).le]

theorem Room.wide (z : Room D n) (r : Ready D) (p : 0 < s) (small : s ≤ D.K) :
    2 < D.root n s := by
  have a : 16 < D.ratio n s := by
    rw [ratio,lt_div_iff₀ (mul_pos r.Np p)]
    have g : D.N ≤ D.L*n := by
      rw [← r.eq,mul_right_comm]
      linarith only [mul_le_mul_of_nonneg_right (z.lower r) r.Np.le,r.Np]
    have t := mul_lt_mul_of_pos_right r.early r.Np
    have q := mul_le_mul_of_nonneg_left small (mul_nonneg (sq_nonneg D.L) r.Np.le)
    have b := pow_le_pow_left₀ r.Np.le g 2
    have c : 1 ≤ D.R := by linarith only [r.rp]
    have d := mul_le_mul_of_nonneg_right c (sq_nonneg (D.L*n))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D.L)
    linarith only [q,t,b,d]
  rw [root,Real.lt_sqrt (by norm_num),Real.lt_sqrt (by norm_num)]
  linarith only [a]

theorem Room.rate (z : Room D n) (r : Ready D) (sp : 1 ≤ s) :
    Rate D.l D.c (D.l*n) s (D.root n s) D.K D.t := by
  have xp := r.Cp.trans_le z.thick
  have p : 0 < s := by linarith
  have b := pow_le_pow_left₀ xp.le (z.upper r) 2
  refine ⟨r.lp,r.cp,r.cu,by linarith [z.lower r],sp,root_pos r (z.np r) p,r.kp,
    ?_,z.wide r p,?_,r.tp.le⟩
  · intro h
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ r.fast
    have := r.lp
    have kp := p.trans_le h
    gcongr
  intro h
  apply le_trans _ r.tail
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  have := r.Lp
  have := r.kp
  gcongr

