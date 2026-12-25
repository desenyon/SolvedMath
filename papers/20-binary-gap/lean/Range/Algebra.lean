module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BinaryRange
open MvPolynomial Finset Equiv

variable (I : Type*) [Fintype I] [DecidableEq I]
def squares : Ideal (MvPolynomial I ℤ) := Ideal.span (Set.range fun i : I => X i ^ 2)
abbrev Box := MvPolynomial I ℤ ⧸ squares I
variable {I}
def var (i : I) : Box I := Ideal.Quotient.mk (squares I) (X i)
def volume (I : Type*) [Fintype I] [DecidableEq I] : Box I := ∏ i : I, var i

omit [Fintype I] [DecidableEq I] in
theorem nil (i : I) : var i * var i = 0 := by
  rw [← sq,var,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

def deg1 (I : Type*) [Fintype I] [DecidableEq I] : I →₀ ℕ :=
  Finsupp.indicator univ (fun _ _ => 1)

theorem invisible (p : MvPolynomial I ℤ) (hp : p ∈ squares I) :
    p.coeff (deg1 I) = 0 := by
  have hh : ∀ q : MvPolynomial I ℤ, (p*q).coeff (deg1 I) = 0 := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro q
      dsimp only
      rw [X_pow_eq_monomial,coeff_mul]
      apply sum_eq_zero
      intro a ha
      have h := DFunLike.congr_fun (mem_antidiagonal.mp ha) i
      have he : Finsupp.single i 2 ≠ a.1 := by
        intro h'
        simp [← h',deg1] at h
        omega
      rw [coeff_monomial,ite_eq_right he,zero_mul]
    | zero => simp
    | add x y _ _ hx hy => intro q; simp [add_mul,hx,hy]
    | smul a x _ hx =>
      intro q
      rw [smul_eq_mul,mul_comm a,mul_assoc,hx]
  simpa using hh 1

theorem volume_inj {a b : ℤ} (h : (a : Box I)*volume I = (b : Box I)*volume I) : a=b := by
  let p : MvPolynomial I ℤ := ∏ i : I, X i
  have hp : p.coeff (deg1 I) = 1 := by
    simpa [p,deg1] using (coeff_prod_X_pow (R:=ℤ) (deg1 I) (fun _ => 1) univ)
  have hm (t : ℤ) : Ideal.Quotient.mk (squares I) (C t*p) = t * volume I := by
    simp [p,volume,var,map_prod,eq_intCast]
  have e := invisible _ (Ideal.Quotient.eq.mp ((hm a).trans (h.trans (hm b).symm)))
  simpa only [← sub_mul,← map_sub,coeff_C_mul,hp,mul_one,sub_eq_zero] using e

theorem product_zero (f : I → I) (hf : ¬ Function.Bijective f) : ∏ i, var (f i) = 0 := by
  have hn : ¬ Function.Injective f := by
    exact fun e => hf ((Finite.injective_iff_bijective).mp e)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,e,hij⟩ := hn
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),← mul_assoc,e,nil,zero_mul]

theorem expansion (A : Matrix I I ℤ) :
    (∏ j, ∑ i, (A i j : Box I) * var i) = (A.permanent : Box I)*volume I := by
  rw [Fintype.prod_sum,Matrix.permanent,Int.cast_sum,sum_mul]
  symm
  refine sum_of_injOn (fun σ : Perm I => (σ : I → I))
    (fun _ _ _ _ e => Equiv.ext (congrFun e)) (fun _ _ => mem_univ _) ?_ ?_
  · intro f _ h
    have hn : ¬ Function.Bijective f := fun hf => h ⟨Equiv.ofBijective f hf,mem_univ _,rfl⟩
    rw [prod_mul_distrib,product_zero f hn,mul_zero]
  · intro σ _
    rw [prod_mul_distrib,Equiv.prod_comp σ var,Int.cast_prod]
    rfl

end BinaryRange
