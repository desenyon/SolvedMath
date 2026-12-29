module
public import E.Spread
public import E.Character

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical ComplexConjugate
variable {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype X]

def flat (X : Type) [Fintype X] [Nonempty X] : Dist X where
  wt _ := 1/size X
  pos _ := (one_div_pos.mpr (size_pos X)).le
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel (size_pos X).ne'

theorem flat_sum [Nonempty X] (f : X → ℝ) : avg (flat X) f = (∑ i, f i)/size X := by
  simp only [avg,flat,← mul_sum,mul_one,div_eq_inv_mul]

def fourier (G : Type) [AddCommGroup G] [Fintype G] := flat (CharF G)

theorem fourier_sum (f : CharF G → ℝ) : avg (fourier G) f = (∑ χ, f χ)/size G := by
  simp only [fourier,flat_sum,size,AddChar.card_eq]

def mass (p : Dist I) (v : I → G) (χ : CharF G) : ℂ := ∑ i, (p.wt i : ℂ) * χ (v i)
def power (p : Dist I) (v : I → G) (χ : CharF G) : ℝ := ‖mass p v χ‖^2
def coll (p : Dist I) (v : I → G) := avg p fun i => avg p fun j => ind (v i=v j)

omit [Fintype G] in
theorem power_nn (p : Dist I) (v : I → G) (χ : CharF G) : 0 ≤ power p v χ := sq_nonneg _

theorem mass_le (p : Dist I) (v : I → G) (χ : CharF G) : ‖mass p v χ‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,AddChar.norm_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (p.pos _),mul_one] using p.total.le

theorem power_le (p : Dist I) (v : I → G) (χ : CharF G) : power p v χ ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mass_le p v χ)

omit [Fintype G] in
theorem power_zero (p : Dist I) (v : I → G) : power p v 0 = 1 := by
  simp [power,mass,AddChar.zero_apply,← Complex.ofReal_sum,p.total]

omit [Fintype G] in
theorem mass_re (p : Dist I) (v : I → G) (χ : CharF G) :
    (mass p v χ).re = avg p (fun i => (χ (v i)).re) := by
  simp [mass,avg,Complex.re_sum,Complex.mul_re]

theorem mean_power (p : Dist I) (v : I → G) :
    avg (fourier G) (power p v) = coll p v := by
  have w (χ : CharF G) : mass p v χ * conj (mass p v χ) =
      ∑ i, ∑ j, ((p.wt i * p.wt j : ℝ) : ℂ) * χ (v i-v j) := by
    unfold mass
    rw [map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_inv,χ.inv_apply_eq_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have e (χ : CharF G) : power p v χ = avg p (fun i => avg p (fun j => (χ (v i-v j)).re)) := by
    have d := w χ
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at d
    simpa only [avg,mul_sum,power,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.ofReal_re,mul_assoc] using congrArg Complex.re d
  have t (a b : G) : avg (fourier G) (fun χ => (χ (a-b)).re) = ind (a=b) := by
    rw [fourier_sum,orth,sub_eq_zero,mul_div_cancel_left₀ _ (size_pos _).ne']
  rw [show power p v = _ from funext e,avg_comm,coll]
  exact avg_eq _ fun i => (avg_comm _ _ _).trans (avg_eq _ fun j => t _ _)

omit [Fintype G] in
theorem flat_power [Nonempty I] (v : I → G) (χ : CharF G) :
    power (flat I) v χ = amp v χ / (size I)^2 := by
  simp only [power,mass,flat,← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (size_pos I)),amp]
  ring

omit [Fintype G] [AddCommGroup G] in
theorem flat_coll [Nonempty I] (v : I → G) : coll (flat I) v = hits v / (size I)^2 := by
  simp only [coll,flat_sum,← sum_div,hits]
  ring
