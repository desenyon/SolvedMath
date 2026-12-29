module
public import P.Split

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {ι : J → I} {w : I → ℝ}
  {x H l : ℝ}

theorem subsum (u : Injective ι) (f : I → ℝ) (nn : ∀ i, 0 ≤ f i) :
    ∑ j, f (ι j) ≤ ∑ i, f i := by
  rw [← sum_image (f:=f) (s:=univ) u.injOn]
  exact sum_le_univ_sum_of_nonneg nn

def lightCount (H : ℝ) (w : I → ℝ) := ∑ i, ind (w i < H)

structure Pool (ι : J → I) (w : I → ℝ) (l x H : ℝ) : Prop where
  inj : Injective ι
  xp : 1000 ≤ x
  lp : 0 < l
  hp : 0 < H
  lo : ∀ i, 1 ≤ w i
  large : 4*x ≤ l*H*size J
  rare : 8*lightCount H w ≤ size J
  spare : ∀ j, 10/size J ≤ l*(w (ι j)-1)

namespace Pool
variable [Nonempty J]

theorem surplus_sum (a : Pool ι w l x H) (f : I → ℝ) (g : ∀ i, 0 ≤ f i)
    (s : Finset I) :
    l*∑ i ∈ s, f i + 10*avg (flat J) (fun j => f (ι j)) ≤
      l*∑ i, w i*f i := by
  have t := subsum a.inj (fun i => l*(w i-1)*f i) fun i =>
    mul_nonneg (mul_nonneg a.lp.le (sub_nonneg.mpr (a.lo i))) (g i)
  have h := (sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_right (a.spare j) (g (ι j))).trans t
  rw [← mul_sum] at h
  have e (i) : l*(w i-1)*f i = l*(w i*f i)-l*f i := by ring
  simp only [e,sum_sub_distrib,← mul_sum] at h
  have b := mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (s:=s) g) a.lp.le
  rw [flat_sum]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [b,h]

theorem far_sum (a : Pool ι w l x H) (f : I → ℝ) (g : ∀ i, 0 ≤ f i)
    (c : ∀ i, f i ≤ 2) (y : 1/2 ≤ avg (flat J) (fun j => f (ι j))) :
    x/2 ≤ l*∑ i, w i*f i := by
  have u (i) : H*f i ≤ w i*f i + 2*H*ind (w i < H) := by
    by_cases d : w i < H
    · rw [yes d,mul_one]
      linarith only [mul_le_mul_of_nonneg_left (c i) a.hp.le,
        mul_nonneg (zero_le_one.trans (a.lo i)) (g i)]
    rw [no d,mul_zero,_root_.add_zero]
    exact mul_le_mul_of_nonneg_right (not_lt.mp d) (g i)
  have e := sum_le_sum (s:=univ) fun i _ => u i
  rw [← mul_sum,sum_add_distrib,← mul_sum,← lightCount] at e
  rw [flat_sum,le_div_iff₀ (size_pos _)] at y
  have r : H*size J/4 ≤ ∑ i, w i*f i := by
    linarith only [e,mul_le_mul_of_nonneg_left (y.trans (subsum a.inj f g)) a.hp.le,
      mul_le_mul_of_nonneg_left a.rare a.hp.le]
  linarith only [a.large,a.xp,mul_le_mul_of_nonneg_left r a.lp.le]

theorem thick (a : Pool ι w l x H) : x ≤ l*∑ i, w i := by
  have y := a.far_sum (fun _ => 1/2) (fun _ => by norm_num)
    (fun _ => by norm_num) (by rw [avg_const])
  rw [← sum_mul] at y
  linarith only [y]
