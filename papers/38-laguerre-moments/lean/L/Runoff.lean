module
public import L.Gradient
public import L.Assemble
@[expose] public section
noncomputable section
namespace Lag.Divided
open Set Filter Topology

def den (u x : ℝ) := alpha u x + 2*u*alphaD u x 1 0
def rho (u x : ℝ) := -alphaD u x 0 2 / den u x
def uD (u x : ℝ) := 2*u*rho u x
def jD (u x : ℝ) := -alpha u x*rho u x
def rD (u x : ℝ) := betaD u x (uD u x) 2

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
include hb

theorem den_eq (a : ℝ) : den (a^2) (b^2) = rateA a b := by
  have ha := hasDerivAt_id' a
  have hh := ha.mul (gradient (ha.pow 2) (hasDerivAt_const a (b^2))
    (dc_pos a hb).ne').1
  have hg := absc_deriv (a:=a) (strip_gap_pos a (Ioo_subset_Ioc_self hb)).ne'
  have he := hh.unique (hg.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => (absc_alpha t hb).symm)))
  rw [←he,den]
  have e := (grad_scale (a^2) (b^2) (2*a) 1 0).1
  simp at e ⊢
  rw [e]; ring

include hp
theorem bend_eq : bend p b = b*meridian p b*rho (meridian p b ^ 2) (b^2) := by
  let a := meridian p b
  let u := a^2
  let x := b^2
  have ha := meridian_deriv hp hb
  have hh := ha.mul (gradient (ha.pow 2) ((hasDerivAt_id' b).pow 2)
    (dc_pos _ hb).ne').1
  have he := (hh.congr_of_eventuallyEq (f₁:=fun _ => p) (by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
    exact (fabric_params hp ht).1)).unique (hasDerivAt_const b p)
  have hg := (grad_combo u x (2*a*bend p b) b 1 0 0 2).1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at he
  simp only [mul_zero,mul_one,add_zero,zero_add,mul_comm b (2:ℝ)] at hg
  change bend p b * alpha u x + a * alphaD u x (2*a*bend p b) (2*b) = 0 at he
  rw [hg] at he
  have hn : 0 < den u x := (den_eq hb a).symm ▸ rateA_pos a (Ioo_subset_Ioc_self hb)
  change bend p b = b*a*rho u x
  rw [rho,←mul_div_assoc,eq_div_iff hn.ne',den]
  unfold u at *
  linear_combination he

omit hp in
theorem rho_ident (a : ℝ) :
    alphaD (a^2) (b^2) (uD (a^2) (b^2)) 2 = jD (a^2) (b^2) := by
  let u := a^2
  let x := b^2
  have hn : 0 < den u x := by
    rw [den_eq hb a];exact rateA_pos a (Ioo_subset_Ioc_self hb)
  have hh := (grad_combo u x (uD u x) 1 1 0 0 2).1
  simp only [mul_zero,mul_one,add_zero,zero_add,one_mul] at hh
  rw [hh,jD,uD,rho]
  field_simp
  unfold den
  ring

theorem meridian_rates :
    let u := meridian p b ^ 2
    let x := b ^ 2
    HasDerivAt (fun t => meridian p t ^ 2) (b*uD u x) b ∧
    HasDerivAt (fun t => alpha (meridian p t ^ 2) (t^2)) (b*jD u x) b ∧
    HasDerivAt (fun t => beta (meridian p t ^ 2) (t^2)) (b*rD u x) b := by
  intro u x
  have hu : HasDerivAt (fun t => meridian p t ^ 2) (b*uD u x) b := by
    convert (meridian_deriv hp hb).pow 2 using 1
    rw [bend_eq hp hb]
    simp [uD,u,x]; ring
  have hx : HasDerivAt (fun t => t^2) (b*2) b := by
    simpa [mul_comm] using! (hasDerivAt_id' b).pow 2
  obtain ⟨hj,hr⟩ := gradient hu hx (dc_pos _ hb).ne'
  rw [(grad_scale u x b (uD u x) 2).1,rho_ident hb] at hj
  rw [(grad_scale u x b (uD u x) 2).2] at hr
  exact ⟨hu,hj,hr⟩
end Lag.Divided
