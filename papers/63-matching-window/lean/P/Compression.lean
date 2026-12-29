module
public import P.Width
public import P.Rescale

@[expose] public section
noncomputable section
namespace Expo.Poisson.Window
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}

variable (h : Window p c)
include h

theorem rescale (U : ℝ) (P Q : Parameters) :
    ∀ᶠ n in atTop, Rescale (frame P (capN U n) (pace p n))
      (frame Q (endN U (P.C^6) n) (endRate p U (P.C^6) n)) (p n) := by
  let H := P.C^6
  have pc : 0 < P.C := by linarith [P.big]
  have hp : 0 < H := pow_pos pc _
  filter_upwards [(h.flow U).plateau P,(h.endFlow U hp).ready Q,
    (h.err U).eventually_le_const zero_lt_one,
    (h.lin U).speed.eventually (eventually_ge_atTop 2)] with n z r b t
  have q : 0 < capN U n := z.r.Np
  have a : 0 < endRate p U H n := r.lp
  have e : 0 < endN U H n := r.Np
  refine ⟨z,r,rfl,?_,?_,?_⟩
  · change pace p n/2 ≤ endRate p U H n/H
    rw [endRate,mul_div_cancel_left₀ _ hp.ne',pace,rate]
    have l : 2/capN U n ≤ p n := (div_le_iff₀ q).mpr t
    field_simp
    linarith only [t,mul_nonneg q.le (sq_nonneg (p n))]
  · change endRate p U H n/H ≤ pace p n
    rw [endRate,mul_div_cancel_left₀ _ hp.ne',pace,rate]
    have l : (p n)^2 ≤ 1/capN U n := (le_div_iff₀ q).mpr (by linarith only [b])
    linarith
  change (1+1/(endRate p U H n*endN U H n))*endRate p U H n ≤ p n*H
  have eq : 1/(endRate p U H n*endN U H n)*endRate p U H n = 1/endN U H n := by
    field_simp
  rw [add_mul,one_mul,eq,endRate,endN]
  exact le_of_eq (by field_simp;ring)
