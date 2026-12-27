module
public import M.Phases
public import M.Fibers
public import M.Transport

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset MeasureTheory
open scoped ComplexConjugate

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

def monom (x : K → D) (z : D → ℂ) := ∏ i, z (x i)

omit [DecidableEq K] in
theorem by_fiber (x : K → D) (z : D → ℂ) :
    monom x z = ∏ d, z d ^ Fintype.card {i // x i = d} := by
  rw [monom,←Fintype.prod_fiberwise x (fun i => z (x i))]
  apply prod_congr rfl
  intro d _
  have h (i : {i // x i = d}) : x i.val = d := i.property
  simp only [h,prod_const,card_univ]

theorem monom_pair (x y : K → D) :
    (∫ z, conj (monom x z) * monom y z ∂cloud D) =
      (Fintype.card {σ : Perm K // y = x ∘ σ}:ℂ) := by
  simp only [by_fiber,map_prod,map_pow,←prod_mul_distrib,cloud]
  rw [integral_fintype_prod_eq_prod (fun d z =>
    conj z ^ Fintype.card {i // x i = d} * z ^ Fintype.card {i // y i = d}),match_card]
  apply prod_congr rfl
  intro d _
  rw [phases]
  split
  next h => simp [h]
  next h => rw [ite_eq_right (Ne.symm h)]

omit [DecidableEq K] [DecidableEq D] in
theorem monom_int (x y : K → D) :
    Integrable (fun z => conj (monom x z) * monom y z) (cloud D) := by
  have h (a : K → D) : Moments (monom a) :=
    Moments.prod univ (fun i z => z (a i)) (fun _ _ => Moments.eval _)
  have hc : Moments (fun z => conj (monom x z)) :=
    ⟨(h x).1.star,fun n => by simp only [Complex.norm_conj]; exact (h x).2 n⟩
  exact (hc.mul (h y)).int

omit [DecidableEq D] in
theorem monom_expand (V : K → D → ℂ) (z : D → ℂ) :
    (∏ i, (↑(‖observe (V i) z‖^2) : ℂ)) =
      ∑ x : K → D, ∑ y : K → D, (conj (word V x) * word V y) *
        (conj (monom x z) * monom y z) := by
  have h : (∏ i, observe (V i) z) = ∑ x, word V x * monom x z := by
    unfold observe
    rw [Fintype.prod_sum (κ:=fun _ => D)]
    simp only [prod_mul_distrib,word,monom]
  simp only [Complex.sq_norm,←Complex.mul_conj,prod_mul_distrib,←map_prod,h,map_sum,map_mul]
  rw [mul_comm,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intros; ring

theorem wick (V : K → D → ℂ) :
    (∫ z, ∏ i, ‖observe (V i) z‖^2 ∂cloud D) = (gram V).permanent.re := by
  let f := fun (x y : K → D) (z : D → ℂ) =>
    (conj (word V x) * word V y) * (conj (monom x z) * monom y z)
  have hi (x y : K → D) : Integrable (f x y) (cloud D) := (monom_int x y).const_mul _
  suffices (((∫ z, ∏ i, ‖observe (V i) z‖^2 ∂cloud D):ℝ):ℂ) = (gram V).permanent by
    exact congrArg Complex.re this
  rw [←integral_complex_ofReal,gram_sum,symmSum_expand,sum_comm]
  simp only [Complex.ofReal_prod,monom_expand]
  rw [integral_finsetSum univ (f:=fun x z => ∑ y, f x y z)
    (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y),←sum_matches x (fun y => conj (word V x)*word V y)]
  apply sum_congr rfl
  intro y _
  unfold f
  rw [integral_const_mul,monom_pair,mul_comm]

end Modulus
