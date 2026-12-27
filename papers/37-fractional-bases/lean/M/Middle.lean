module
public import M.Lines

@[expose] public section
noncomputable section
namespace Bases
open Real Finset Modulus
open scoped ComplexConjugate

variable {D : Type} [Fintype D]
def pairFun (x y : D → ℂ) (s d : D) : ℂ := x s * y d + y s * x d

structure Middle (x y z : D → ℂ) : Prop where
  unit : normalized z
  left : ∀ w, normalized w → overlap x w ≤ overlap z w + √(1-overlap x y)
  right : ∀ w, normalized w → overlap y w ≤ overlap z w + √(1-overlap x y)
  split : ∀ s t,
    ∑ d, conj (pairFun x y s d) * pairFun x y t d =
      ((overlap x y * (2+2*overlap x y):ℝ):ℂ) * (conj (z s)*z t) +
      ((1-overlap x y:ℝ):ℂ) * (conj (x s)*x t + conj (y s)*y t)

theorem pair_expand {x y : D → ℂ} (hx : normalized x) (hy : normalized y) (s t : D) :
    ∑ d, conj (pairFun x y s d) * pairFun x y t d =
      conj (x s)*x t + conj (y s)*y t +
        conj (x s)*y t * dot y x + conj (y s)*x t * dot x y := by
  have e (d : D) : conj (pairFun x y s d) * pairFun x y t d =
      conj (x s)*x t * (conj (y d)*y d) + conj (y s)*y t * (conj (x d)*x d) +
      conj (x s)*y t * (conj (y d)*x d) + conj (y s)*x t * (conj (x d)*y d) := by
    simp only [pairFun,map_mul,map_add]
    ring
  simp only [e,sum_add_distrib,←mul_sum]
  unfold dot
  unfold normalized at hx hy
  rw [hx,hy,mul_one,mul_one]

theorem trace_pair {x y z : D → ℂ} (hx : normalized x) (hy : normalized y)
    {a : ℂ} (ha : ‖a‖ = 1) (h : a * dot x y = (overlap x y : ℂ))
    (hν : ∀ d, (√(2+2*overlap x y):ℂ) * z d = x d + a*y d) (s t : D) :
    ∑ d, conj (pairFun x y s d) * pairFun x y t d =
      ((overlap x y * (2+2*overlap x y):ℝ):ℂ) * (conj (z s)*z t) +
      ((1-overlap x y:ℝ):ℂ) * (conj (x s)*x t + conj (y s)*y t) := by
  let r := overlap x y
  have hn := nn x y
  have hc : conj a * a = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha];norm_num
  have hxy : dot x y = conj a * (r:ℂ) := by
    unfold r;rw [←h,←mul_assoc,hc,one_mul]
  have hyx : dot y x = a * (r:ℂ) := by
    rw [dot_rev,hxy,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  have e : ((2+2*r:ℝ):ℂ) * (conj (z s)*z t) =
      (conj (x s)+conj a*conj (y s)) * (x t + a*y t) := by
    have hp : 0 ≤ 2+2*r := by unfold r; positivity
    have he : ((2+2*r:ℝ):ℂ) = (√(2+2*r):ℂ)*(√(2+2*r):ℂ) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hp]
    rw [he,←hν t,←map_mul,←map_add,←hν s,map_mul,Complex.conj_ofReal]
    ring
  rw [pair_expand hx hy,hxy,hyx,Complex.ofReal_mul,mul_assoc (overlap x y:ℂ),e]
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  unfold r
  linear_combination -(overlap x y:ℂ) * conj (y s) * y t * hc

theorem inverse_eq {a b c : ℂ} (h : a ≠ 0) : a⁻¹*b = c ↔ b = a*c := by
  rw [←mul_right_inj' h,mul_inv_cancel_left₀ h]

theorem middle_exists {x y : D → ℂ} (hx : normalized x) (hy : normalized y)
    (h : 99/100 ≤ overlap x y) : ∃ z, Middle x y z := by
  obtain ⟨a,ha,hxy⟩ := phase_exists x y (by linarith)
  let v := a • y
  have hv : normalized v := rotate ha hy
  have hxv : dot x v = (overlap x y:ℂ) := hxy
  have hvx : dot v x = (overlap x y:ℂ) := by rw [dot_rev,hxv,Complex.conj_ofReal]
  let r := overlap x y
  let l := √(2+2*r)
  let z : D → ℂ := (l:ℂ)⁻¹ • (x + v)
  have hr : 99/100 ≤ r := h
  have hl : 0 < l := sqrt_pos.mpr (by linarith)
  have he : l*l = 2+2*r := Real.mul_self_sqrt (by linarith)
  have he' : (l:ℂ)*(l:ℂ) = 2+2*(r:ℂ) := by exact_mod_cast he
  have hz (d : D) : (l:ℂ)*z d = x d + a*y d := by
    change (l:ℂ)*((l:ℂ)⁻¹*(x d+a*y d)) = _
    rw [mul_inv_cancel_left₀ (by exact_mod_cast hl.ne')]
  have hdz (u : D → ℂ) : dot u z = (l:ℂ)⁻¹ * (dot u x + dot u v) := by
    rw [show z = _ from rfl,inner_scale_right,dot_rev (x+v) u,inner_add,map_add]
    rw [←dot_rev,←dot_rev]
  have hxz : dot x z = (l:ℂ)/2 := by
    rw [hdz,hxv,show dot x x = 1 from hx,inverse_eq (by exact_mod_cast hl.ne')]
    unfold r at he'
    linear_combination -he'/2
  have hvz : dot v z = (l:ℂ)/2 := by
    rw [hdz,hvx,show dot v v = 1 from hv,inverse_eq (by exact_mod_cast hl.ne')]
    unfold r at he'
    linear_combination -he'/2
  have uz : normalized z := by
    change dot ((l:ℂ)⁻¹ • (x+v)) z = 1
    rw [inner_scale,map_inv₀,Complex.conj_ofReal,inner_add,hxz,hvz,
      inverse_eq (by exact_mod_cast hl.ne')]
    ring
  have bound : √(2-2*((l:ℂ)/2).re) ≤ √(1-overlap x y) := by
    apply Real.sqrt_le_sqrt
    have hr' : r ≤ 1 := cap hx hy
    have hle : 1+r ≤ l := by nlinarith
    simp only [Complex.div_ofNat_re,Complex.ofReal_re]
    unfold r at hle
    linarith
  refine ⟨z,uz,?_,?_,trace_pair hx hy ha (by rwa [inner_scale_right] at hxy) hz⟩
  · intro w hw
    have e := triangle hx uz hw
    rw [hxz] at e
    linarith
  intro w hw
  have e := triangle hv uz hw
  rw [hvz,show overlap v w = overlap y w by
    unfold overlap v;rw [inner_scale,norm_mul,RCLike.norm_conj,ha,one_mul]] at e
  linarith

end Bases
