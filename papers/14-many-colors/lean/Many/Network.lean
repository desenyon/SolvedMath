import Many.Scalar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace Many
open Real Finset
open scoped Nat
variable {V : Type} [Fintype V] [DecidableEq V]
variable (N : V → Finset V)

def Sym (N : V → Finset V) := ∀ i j, i ∈ N j → j ∈ N i

lemma flipSum (h : Sym N) (u : V → V → ℝ) :
    (∑ i, ∑ j ∈ N i, u i j) = ∑ i, ∑ j ∈ N i, u j i := by
  have a (i : V) (v : V → ℝ) : ∑ j ∈ N i, v j = ∑ j, if j ∈ N i then v j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [show i ∈ N j ↔ j ∈ N i from ⟨h i j,h j i⟩]

variable (b : V → ℕ)
def D (i : V) := ∑ j ∈ N i, b j
def T (i : V) := ∑ j ∈ N i, (b j : ℝ) * p (D N b j)
def A (i : V) := price (D N b i) (T N b i)
def cost := ∑ i, ((b i:ℝ) * f (D N b i)/2 - log ((b i)!:ℝ))

lemma budget (h : Sym N) :
    ∑ i, ∑ j ∈ N i, (b i:ℝ)*b j*(A N b i*A N b j) ≤ ∑ i, (b i:ℝ) := by
  let u (i j : V) := (b i:ℝ)*b j*(p (D N b j)*exp (1-T N b i))
  calc
    _ ≤ ∑ i, ∑ j ∈ N i, (u i j + u j i)/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact (mul_le_mul_of_nonneg_left (pair (D N b i) (D N b j) (T N b i) (T N b j))
        (by positivity : 0 ≤ (b i:ℝ)*b j)).trans_eq (by unfold u;ring)
    _ = ∑ i, ∑ j ∈ N i, u i j := by
      simp only [← sum_div,sum_add_distrib]
      linarith only [flipSum N h u]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      have l : (∑ j ∈ N i, u i j) = b i * (T N b i * exp (1-T N b i)) := by
        unfold T
        rw [sum_mul,mul_sum]
        exact sum_congr rfl fun j _ => by unfold u T;ring
      rw [l]
      simpa using mul_le_mul_of_nonneg_left (mass (T N b i)) (Nat.cast_nonneg (α:=ℝ) (b i))

def subPair (x y : V) (i : V) : ℕ := b i - (if i=x then 1 else 0) - (if i=y then 1 else 0)

lemma stepCost (h : Sym N) (irr : ∀ i, i ∉ N i) {x y : V}
    (adj : y ∈ N x) (hx : 0 < b x) (hy : 0 < b y) :
    exp (cost N (subPair b x y)) ≤
      exp (cost N b) * ((b x:ℝ)*b y*(A N b x*A N b y)) := by
  let c := subPair b x y
  have xy : x ≠ y := by rintro rfl;exact irr x adj
  have delta (i : V) :
      b i = c i + (if i=x then 1 else 0) + (if i=y then 1 else 0) := by
    by_cases a : i=x
    · subst i;simp [c,subPair,xy];omega
    by_cases l : i=y
    · subst i;simp [c,subPair,xy.symm];omega
    simp [c,subPair,a,l]
  have deg (i : V) : D N b i = D N c i + (if x ∈ N i then 1 else 0) +
      (if y ∈ N i then 1 else 0) := by
    unfold D
    conv => lhs; arg 2; ext j; rw [delta j]
    simp [sum_add_distrib]
  have dx : D N c x = D N b x - 1 := by simp [deg x,irr,adj]
  have dy : D N c y = D N b y - 1 := by simp [deg y,irr,h _ _ adj]
  let R (i : V) := (b i:ℝ) * p (D N b i)
  let L (i : V) := f (D N c i)/2 - log (b i:ℝ)
  have fact (i : V) : log ((b i)!:ℝ) = log ((c i)!:ℝ) +
      (if i=x then log (b i:ℝ) else 0) + (if i=y then log (b i:ℝ) else 0) := by
    have m (e : b i = c i + 1) :
        log ((b i)!:ℝ) = log ((c i)!:ℝ) + log (b i:ℝ) := by
      rw [e,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),add_comm]
    have e := delta i
    by_cases a : i=x
    · subst i;simp only [ite_true,ite_eq_right xy,add_zero] at e ⊢;exact m e
    by_cases l : i=y
    · subst i;simp only [ite_true,ite_eq_right xy.symm,add_zero] at e ⊢;exact m e
    simp [a,l] at e
    simp [a,l,e]
  have part (i : V) :
      (if i=x then L i else 0) + (if i=y then L i else 0) +
      ((if x ∈ N i then R i else 0) + (if y ∈ N i then R i else 0))/2 ≤
      ((b i:ℝ)*f (D N b i)/2 - log ((b i)!:ℝ)) -
      ((c i:ℝ)*f (D N c i)/2 - log ((c i)!:ℝ)) := by
    have e : D N c i ≤ D N b i := by rw [deg i];omega
    have z := mul_le_mul_of_nonneg_left (slope e) (Nat.cast_nonneg (α:=ℝ) (b i))
    have u : (b i:ℝ) = (c i:ℝ) + (if i=x then 1 else 0) + (if i=y then 1 else 0) := by
      exact_mod_cast delta i
    have v : (D N b i:ℝ) = (D N c i:ℝ) + (if x ∈ N i then 1 else 0) +
        (if y ∈ N i then 1 else 0) := by exact_mod_cast deg i
    have zz := congrArg (fun t : ℝ => t * f (D N c i)) u
    have dd : (D N b i:ℝ) - D N c i = (if x ∈ N i then 1 else 0) +
        (if y ∈ N i then 1 else 0) := by linarith only [v]
    rw [dd] at z
    rw [fact]
    simp only [add_mul,ite_mul,one_mul,zero_mul] at zz
    simp only [add_mul,ite_mul,one_mul,zero_mul,mul_add,mul_ite,mul_zero] at z
    have idL (j : V) : (if i=j then L i else 0) =
        (if i=j then f (D N c i) else 0)/2 - (if i=j then log (b i:ℝ) else 0) := by
      by_cases hij : i=j <;> simp [hij,L]
    rw [idL,idL]
    unfold R
    linarith only [z,zz]
  have sm (i : V) : (∑ j, if i ∈ N j then R j else 0) = T N b i := by
    simp_rw [show ∀ j, i ∈ N j ↔ j ∈ N i from fun j => ⟨h _ _,h _ _⟩]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter];rfl
  have a := sum_le_sum (s:=univ) (fun i _ => part i)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,sm,sum_ite_eq',mem_univ,ite_true] at a
  have h1 : cost N c ≤ cost N b +
      (log (b x:ℝ)+log (b y:ℝ) + (-(f (D N b x-1)+T N b x)/2 +
        -(f (D N b y-1)+T N b y)/2)) := by
    unfold L at a
    rw [dx,dy] at a
    unfold cost
    simp only [sum_sub_distrib,← sum_div]
    linarith only [a]
  refine (exp_le_exp.mpr h1).trans_eq ?_
  simp only [exp_add,exp_log (by exact_mod_cast hx : 0 < (b x:ℝ)),
    exp_log (by exact_mod_cast hy : 0 < (b y:ℝ)),A,price]
end Many
