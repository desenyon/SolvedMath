module
public import S.Frame
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Four
open Finset MvPolynomial Matrix

def ex (j : Fin 3) (k i : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (2*i) + Finsupp.single j (2*(k-i))
def amp (k i : ℕ) : ℝ := (-2:ℝ)^(k-i)*k.choose i

theorem qpow (j : Fin 3) (k : ℕ) :
    quad j ^ k = ∑ i ∈ range (k+1), monomial (ex j k i) (amp k i) := by
  rw [quad,add_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [←pow_mul,mul_pow,←pow_mul,X_pow_eq_monomial,←map_pow,X_pow_eq_monomial,
    C_mul_monomial,monomial_mul_monomial,←map_natCast (C (σ:=Fin 3) (R:=ℝ)),mul_comm,
    C_mul_monomial]
  simp [ex,amp,mul_comm]

def loc (k : ℕ) (p : ℕ × ℕ) := ex 1 k p.1 + ex 2 k p.2

theorem expanded (k : ℕ) :
    ∏ i, lf (repeated k i) =
    ∑ p ∈ range (k+1) ×ˢ range (k+1),
      monomial (loc k p) (amp k p.1 * amp k p.2) := by
  rw [all_rep,qpow,qpow,sum_product,sum_mul]
  simp only [mul_sum,loc,monomial_mul_monomial]

theorem loc1 (k i j : ℕ) : loc k (i,j) 1 = 2*(k-i) := by
  norm_num [loc,ex,Finsupp.single_apply]

theorem loc2 (k i j : ℕ) : loc k (i,j) 2 = 2*(k-j) := by
  norm_num [loc,ex,Finsupp.single_apply]

theorem loc0 (k i j : ℕ) : loc k (i,j) 0 = 2*(i+j) := by
  norm_num [loc,ex,Finsupp.single_apply,mul_add]

theorem loc_inj (k : ℕ) :
    Set.InjOn (loc k) ↑(range (k+1) ×ˢ range (k+1)) := by
  rintro ⟨i,j⟩ hi ⟨p,q⟩ hp e
  have u := DFunLike.congr_fun e 1
  have v := DFunLike.congr_fun e 2
  rw [loc1,loc1] at u
  rw [loc2,loc2] at v
  simp only [mem_coe,mem_product,mem_range] at hi hp
  exact Prod.ext (show i = p by omega) (show j = q by omega)

def fac (i : ℕ) : ℝ := i.factorial
theorem loc_weight (k i j : ℕ) :
    weight (loc k (i,j)) = fac (2*(i+j)) * fac (2*(k-i)) * fac (2*(k-j)) := by
  simp [weight,Fin.prod_univ_succ,loc1,loc2,loc0,fac,mul_assoc]

open scoped Kronecker in
theorem permanent_expanded (k : ℕ) :
    3^(4*k) * (simplex ⊗ₖ ones k).permanent =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
        fac (2*(i+j)) * fac (2*(k-i)) * fac (2*(k-j)) * (amp k i * amp k j)^2 := by
  have h := gram_diag (repeated k) _ _ _ (expanded k) (loc_inj k)
  simpa only [gram_eq,permanent_smul,Fintype.card_prod,Fintype.card_fin,sum_product,loc_weight] using h
end Four
