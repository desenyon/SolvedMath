module
public import M.Selected
public import M.Upper

@[expose] public section
noncomputable section
namespace Remainder
open Finset Matrix Modulus Real Transposition
open scoped Matrix ComplexConjugate
variable {K : Type} [Fintype K] {n l : ℕ}

def realPart (V : K → D → ℂ) := (gram V).map Complex.re

theorem realPart_psd (V : K → D → ℂ) : (realPart V).PosSemidef := by
  let X : Matrix D K ℝ := Matrix.of fun d i => (V i d).re
  let Y : Matrix D K ℝ := Matrix.of fun d i => (V i d).im
  have e : realPart V = Xᴴ * X + Yᴴ * Y := by
    ext i j
    simp [realPart,Complex.re_sum,mul_apply,Complex.mul_re,X,Y,sum_add_distrib]
  rw [e]
  exact (posSemidef_conjTranspose_mul_self X).add (posSemidef_conjTranspose_mul_self Y)

theorem row_real (z u : ℂ) (a b : ℝ) :
    (∑ d : D, conj (row z a d) * row u b d).im = 0 := by
  simp only [D,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (conj (conj z) * conj u + (conj z * u + conj (a:ℂ) * (b:ℂ))).im = 0
  simp [Complex.mul_im]
  ring

variable [Start]
def trial (n l : ℕ) := augment (array n l)

theorem real_trial (n l : ℕ) : liftA (realPart (trial n l)) = gram (trial n l) := by
  have e (i : Option (Idx n l)) : ∃ z a, trial n l i = row z a := by
    cases i with
    | none =>
      refine ⟨0,1,?_⟩
      funext d; fin_cases d <;> simp [trial,augment,row]
    | some i => exact ⟨phase i,level i,rfl⟩
  ext i j : 1
  apply Complex.ext
  · rfl
  · rw [liftA,Matrix.map_apply,Complex.ofReal_im,gram_apply]
    obtain ⟨a,b,h⟩ := e i
    obtain ⟨c,d,g⟩ := e j
    rw [h,g]; exact (row_real a c b d).symm

theorem trial_diag (i : Option (Idx n l)) : 0 < realPart (trial n l) i i := by
  change 0 < (∑ d : D, conj (trial n l i d) * trial n l i d).re
  have e (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [Complex.re_sum]
  simp only [e]
  have ex : ∃ d, ‖trial n l i d‖ = 1 := by
    cases i with
    | none => exact ⟨2,norm_one⟩
    | some j => exact ⟨1,phase_unit j⟩
  obtain ⟨d,hd⟩ := ex
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun d => ‖trial n l i d‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ d))
  rw [hd]; norm_num

theorem witness (h : Scale n l) (hl : first^2 ≤ l) :
    ∃ x ∈ realScores (n+1), log n - log first - tax ≤ x * (1+discount*reserve)^2 := by
  let A := realPart (trial n l)
  have p := realPart_psd (trial n l)
  have d := trial_diag (n:=n) (l:=l)
  let x := realSelected A / A.permanent
  refine ⟨x,⟨Idx n l,inferInstance,inferInstance,A,by rw [card_array h],p,d,rfl⟩,?_⟩
  have hu : liftA A = gram (augment (array n l)) := real_trial _ _
  have pd : 0 < A.permanent := by
    have a := per_positive (lift_psd p) (fun i => d i)
    rw [per_lift,Complex.ofReal_re] at a
    exact a
  have lo := numerator h
  have hi := denominator h
  rw [←hu,lift_selected] at lo
  rw [←hu,per_lift,Complex.ofReal_re] at hi
  have pn : 0 ≤ load n l := sum_nonneg fun _ _ => by positivity
  have fp : 0 < 2*fac n := by have := fac_pos n; positivity
  have px : 0 ≤ x := div_nonneg (le_trans (mul_nonneg fp.le pn) lo) pd.le
  apply (load_large h hl).trans
  apply le_of_mul_le_mul_left _ fp
  have eq : x*A.permanent = realSelected A := div_mul_cancel₀ _ pd.ne'
  linarith only [mul_le_mul_of_nonneg_left hi px,eq,lo]

end Remainder
