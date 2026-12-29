module
public import P.Shift
public import P.Plateau

@[expose] public section
noncomputable section
namespace Expo.Poisson.Flow
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}

variable (h : Flow X y c)
include h

theorem plateau (P : Parameters) : ∀ᶠ n in atTop, Plateau (frame P (X n) (y n)) := by
  filter_upwards [h.ready P,h.speed.eventually (eventually_ge_atTop (P.C^6)),
    h.beats 5 (a:=10000*P.C^6) zero_lt_one] with n a b d
  refine ⟨a,b,?_⟩
  have q : 0 < X n := a.Np
  have r : 0 < y n := a.lp
  change P.C^6*(X n)^2*y n ≤ (X n/(100*(y n*X n)^2))^2
  field_simp
  apply le_of_mul_le_mul_left _ q
  linarith only [d]

theorem high (P : Parameters) : Tendsto
    (fun n => volume (frame P (X n) (y n))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have pc : 0 < P.C := by linarith [P.big]
  filter_upwards [h.ready P,h.beats 2 (a:=b) (sq_pos_of_pos pc)] with n r t
  have q : 0 < X n := r.Np
  have w : 0 < y n := r.lp
  change b ≤ (P.C/y n)^2/X n
  field_simp
  apply le_of_mul_le_mul_right _ q
  linarith only [t]

theorem large (P : Parameters) {a : ℝ} (ap : 0 < a) :
    ∀ᶠ n in atTop, (frame P (X n) (y n)).K ≤
      a*volume (frame P (X n) (y n))*exp (-P.C) := by
  have pc : 0 < P.C := by linarith [P.big]
  filter_upwards [h.ready P,h.beats 7 (a:=64)
    (show 0 < a*P.C^2*exp (-P.C) by positivity)] with n r t
  have q : 0 < X n := r.Np
  have w : 0 < y n := r.lp
  change 64*(y n*X n)^5 ≤ a*((P.C/y n)^2/X n)*exp (-P.C)
  field_simp
  apply le_of_mul_le_mul_right _ q
  linarith only [t]

theorem rare (P : Parameters) (a : ℝ) :
    Tendsto (fun n => y n*a*(P.R*volume (frame P (X n) (y n)))) atTop (𝓝 0) := by
  have q := (tendsto_inv_atTop_zero.comp h.speed).const_mul (a*P.R*P.C^2)
  rw [mul_zero] at q
  apply q.congr'
  filter_upwards [h.ready P] with n r
  have t : 0 < X n := r.Np
  have w : 0 < y n := r.lp
  change _*((y n*X n)⁻¹) = _*(P.R*((P.C/y n)^2/X n))
  field_simp

