module
public import P.ThinCap

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {D E : Data} {p s n m : ℝ}

def lastWall (D E : Data) :=
  exp (101+E.a*(E.C-cutoff D/(2*D.C)+log (E.R*cutoff D*D.C)))
def lastFund (E : Data) := tollScale*(2/E.C)+exp (2-E.g)+1/E.N

theorem fund_cap (r : Ready E) (mp : 0 ≤ m) (q : m ≤ n) (p : 0 < n) (hi : n ≤ E.N) :
    E.fund n m ≤ lastFund E := by
  have a := r.lp
  have b := r.Cp
  have c := r.Np
  have y : max 0 (2/E.C-1/(E.l*(n+m))) ≤ 2/E.C :=
    max_le (by positivity) (sub_le_self _ (by positivity))
  rw [fund,clock,lastFund]
  apply (add_le_add (mul_le_mul_of_nonneg_left y (show 0 ≤ tollScale from (exp_pos _).le))
    (mul_le_mul_of_nonneg_right (q.trans hi) (show 0 ≤ E.u+E.t by unfold Data.u Data.t;positivity))).trans
  rw [Data.u,Data.t]
  exact le_of_eq (by field_simp;ring)

theorem Rescale.ratio (r : Rescale D E p)
    (np : 0 < n) (sp : 0 < s) (q : volume D/D.C ≤ s) (hi : D.l*n ≤ D.C) :
    E.ratio n s ≤ E.R*cutoff D*D.C := by
  have a := r.top.r.Np
  have b := r.top.r.Cp
  have c := r.top.r.lp
  have t := r.top.hp
  have e := r.ready.Rp
  rw [Data.ratio,r.size_eq]
  rw [volume] at q
  have u := pow_le_pow_left₀ (mul_pos c np).le hi 2
  field_simp at q ⊢
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos c)
  linarith only [mul_le_mul_of_nonneg_left q b.le,u]

theorem Rescale.wall (r : Rescale D E p) (sp : 1 ≤ s) (q : volume D/D.C ≤ s)
    (lo : 1 ≤ D.C*D.l*n) (hi : D.l*n ≤ D.C) : E.wall n s ≤ lastWall D E := by
  have a := r.top.r.Cp
  have b := r.top.r.lp
  have c := r.top.hp
  have np := pos_of_mul_pos_right (zero_lt_one.trans_le lo) (mul_pos a b).le
  have t : 0 < s := by linarith
  have d := log_le_log (ratio_pos r.ready np t) (r.ratio np t q hi)
  have m : 0 ≤ log (E.R*cutoff D*D.C) := log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by linarith [r.ready.rp]) (by linarith [r.top.x,r.top.xh])) r.top.c)
  have e : cutoff D/(2*D.C) ≤ E.l*n := by
    rw [div_le_iff₀ (by positivity)]
    have y := r.lower
    rw [le_div_iff₀ c] at y
    linarith only [mul_le_mul_of_nonneg_right lo c.le,
      mul_le_mul_of_nonneg_right y (mul_pos a np).le]
  have j : 100/√s ≤ 100 := div_le_self (by norm_num)
    (by rw [le_sqrt (by norm_num) t.le];linarith)
  have v := mul_le_mul_of_nonneg_left e r.ready.ap.le
  have f : exp (E.height n s) ≤ lastWall D E := by
    rw [height,bare,lastWall,exp_le_exp]
    linarith only [v,j,mul_le_mul_of_nonneg_left d r.ready.ap.le]
  have g : exp (E.bare n s) ≤ lastWall D E := by
    rw [bare,lastWall,exp_le_exp]
    linarith only [v,j,mul_nonneg r.ready.ap.le m]
  exact max_le f (by linarith only [f,g])
