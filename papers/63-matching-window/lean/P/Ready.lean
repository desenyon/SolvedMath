module
public import P.LateFlow

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem Ok.late_ok (a : d.Ok c ε) (v : d.Valid P Q c) (h : Window p c) :
    ∀ᶠ n in atTop, (d.late P p n).Ok := by
  have l : 0 < 1+6*d.δ := by linarith [a.dp]
  filter_upwards [(h.flow d.U).plateau P,a.regime P h,
    ((h.flow d.U).rare P (8*P.C*(P.C^6)^4)).eventually_le_const zero_lt_one,
    (h.flow d.U).large P l] with n r g b t
  have k : 0 < P.R := r.r.Rp
  refine ⟨r,g.low,g.high,rfl,l,a.bp,g.small,v.big,one_div_nonneg.mpr
    (mul_pos a.dp r.vol).le,(mul_pos k r.vol).le,?_,t,(half_pos a.ep).le⟩
  simp only [late,cutoff,frame]
  simp only [frame] at b
  linarith only [b]

theorem Ok.last (a : d.Ok c ε) (v : d.Valid P Q c) (h : Window p c) :
    ∀ᶠ n in atTop, Stage.Terminal (d.late P p n) (d.terminal P Q p n) := by
  filter_upwards [a.late_ok v h,h.rescale d.U P Q,
    (last_limit d P Q h).eventually_le_const v.last] with n r b l
  exact ⟨r,b,show d.δ ≤ 1 by linarith [a.ds],one_div_pos.mpr (mul_pos a.dp r.vol),
    mul_le_mul_of_nonneg_right v.size r.vol.le,l⟩

theorem Ok.gap (a : d.Ok c ε) (v : d.Valid P Q c) {Z : ℝ} (q : 2 ≤ d.δ*Z) :
    (1+d.δ)*Z+1/(1/(d.δ*Z))+Z/P.C+2 ≤ (1+6*d.δ)*Z*exp (-d.δ) := by
  have z := pos_of_mul_pos_right (by linarith : 0 < d.δ*Z) a.dp.le
  have t : Z/P.C ≤ d.δ*Z := by
    rw [div_le_iff₀ (by linarith [P.big] : 0 < P.C)]
    linarith only [mul_le_mul_of_nonneg_right v.big z.le,z]
  have b : 1+4*d.δ ≤ (1+6*d.δ)*exp (-d.δ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_one_le_exp (-d.δ)) (show 0 ≤ 1+6*d.δ by linarith [a.dp]))
    nlinarith only [a.ds,a.dp]
  rw [one_div_one_div]
  linarith only [q,t,mul_le_mul_of_nonneg_right b z.le]

theorem Ok.boundary (a : d.Ok c ε) (v : d.Valid P Q c) (h : Window p c) :
    ∀ᶠ n in atTop, Boundary (d.middle P p n) (d.late P p n)
      (d.terminal P Q p n) d.δ := by
  filter_upwards [a.regime P h,a.last v h,
    (((h.flow d.U).high P).const_mul_atTop a.dp).eventually (eventually_ge_atTop 2),
    (late_limit d P h).eventually_le_const v.stage] with n r t q b
  refine ⟨r,t,rfl,rfl,rfl,a.dp,a.single,le_rfl,a.gap v q,?_,?_,b⟩
  · change (1+6*d.δ)*P.C^2 ≤ (1+8*d.δ)*(P.C-3*pace p n)^2
    have k : pace p n ≤ 1 := by
      have u : pace p n ≤ 1/(P.C^6) := t.ok.toPlateau.small
      exact u.trans (div_le_self zero_le_one (one_le_pow₀ (by linarith [P.big])))
    have z : 0 < P.C := by linarith [P.big]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ P.C-3 by linarith [P.big]) (by linarith : P.C-3 ≤ P.C-3*pace p n) 2)
        (show 0 ≤ 1+8*d.δ by linarith [a.dp]))
    linarith only [mul_le_mul_of_nonneg_left v.big z.le,
      mul_le_mul_of_nonneg_left a.ds z.le,z,a.dp]
  change d.δ ≤ P.C-3*pace p n
  have k : pace p n ≤ 1 := t.ok.toPlateau.small.trans
    (div_le_self zero_le_one (show 1 ≤ P.C^6 from one_le_pow₀ (by linarith [P.big])))
  linarith [a.ds,P.big]

