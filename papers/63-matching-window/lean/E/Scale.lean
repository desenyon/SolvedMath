module
public import E.Atom

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

def scaled (d : Fin n → F) (A : Arr F n m) : Arr F n m :=
  fun j i => d i * A j i

omit [Fintype F] in
theorem pm_scaled (d : Fin n → F) (A : Arr F n n) :
    pm (scaled d A) = (∏ i, d i) * pm A := by
  rw [pm,pm,Matrix.permanent,Matrix.permanent,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply,scaled,prod_mul_distrib]

omit [Fintype F] in
theorem bad_scaled (d : Fin n → F) (u : ∀ i, d i ≠ 0) (A : Arr F n m) :
    Bad (scaled d A) ↔ Bad A := by
  have a (r : Fin m → Fin n) :
      minor (scaled d A) r = 0 ↔ minor A r = 0 := by
    change pm (scaled (fun j => d (r j)) (fun i j => A i (r j))) = 0 ↔ _
    rw [pm_scaled,mul_eq_zero]
    exact or_iff_right (prod_ne_zero_iff.mpr (fun i _ => u (r i)))
  simp only [Bad,a]

def tilt (d : F) (u : d ≠ 0) (p : Dist F) : Dist F where
  wt x := p.wt (d*x)
  pos _ := p.pos _
  total := (Equiv.sum_comp (Equiv.mulLeft₀ d u) p.wt).trans p.total

def tilted (d : Fin n → F) (u : ∀ i, d i ≠ 0) (L : Laws F n m) : Laws F n m :=
  fun j i => tilt (d i) (u i) (L j i)

theorem scale_avg (d : Fin n → F) (u : ∀ i, d i ≠ 0) (L : Laws F n m)
    (f : Arr F n m → ℝ) :
    avg (entries L) f = avg (entries (tilted d u L)) (fun A => f (scaled d A)) := by
  let a : V F n ≃ V F n := Equiv.piCongrRight fun i => Equiv.mulLeft₀ (d i) (u i)
  let b : Arr F n m ≃ Arr F n m := Equiv.piCongrRight fun _ => a
  exact (Equiv.sum_comp b (fun A => (entries L).wt A * f A)).symm

theorem tilt_two {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) (x y : F)
    (u : y-x ≠ 0) (χ : CharF F) :
    coef (tilt (y-x) u (twoLaw t a b x y)) χ =
    χ ((y-x)⁻¹*x) * ((1-(t:ℂ)) + (t:ℂ)*χ 1) := by
  have s : (y-x)⁻¹*y = (y-x)⁻¹*x + 1 := by
    rw [← sub_eq_iff_eq_add',← mul_sub,inv_mul_cancel₀ u]
  have h (i z : F) : (y-x)*i=z ↔ i=(y-x)⁻¹*z := by field_simp
  simp only [coef,tilt,twoLaw,ind,h,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_one,apply_ite (Complex.ofReal),Complex.ofReal_zero,
    add_mul,ite_mul,mul_ite,mul_one,mul_zero,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,
    ↓reduceIte]
  rw [s,χ.map_add_eq_mul]
  ring

theorem chord {t : ℝ} (χ : CharF F) :
    ‖(1-(t:ℂ)) + (t:ℂ)*χ 1‖^2 = 1 - 2*t*(1-t)*loss χ 1 := by
  have a := Complex.sq_norm (χ 1)
  rw [χ.norm_apply,Complex.normSq_apply] at a
  rw [Complex.sq_norm,Complex.normSq_apply,loss]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.sub_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  linarith only [congrArg ((t^2:ℝ) * ·) a]

theorem tilt_decay {t l w : ℝ} (a : 0 ≤ t) (b : t ≤ 1) (x y : F)
    (u : y-x ≠ 0) (h : l*w ≤ t*(1-t)) : DecayLaw l w (tilt (y-x) u (twoLaw t a b x y)) := by
  intro χ
  rw [tilt_two,norm_mul,χ.norm_apply,one_mul]
  have z := add_one_le_exp (2*(-(l*w)*loss χ 1))
  rw [two_mul (-(_*_)*_),exp_add,← pow_two] at z
  have s : ‖1-(t:ℂ)+(t:ℂ)*χ 1‖^2 ≤ exp (-(l*w)*loss χ 1)^2 := by
    rw [chord]
    linarith only [z,mul_le_mul_of_nonneg_right h (loss_nn χ 1)]
  exact le_of_sq_le_sq s (exp_pos _).le
