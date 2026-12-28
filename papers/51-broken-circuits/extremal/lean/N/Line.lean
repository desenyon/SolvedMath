module
public import N.Windows

@[expose] public section
noncomputable section
namespace Gap
open Finset Polynomial
open scoped Classical

abbrev Vec (K : Type) (d : ℕ) := Fin d → K
variable {K : Type} [Field K] [Fintype K] {p d h : ℕ}

def mon (e : Powers d) (x : Vec K d) : K := ∏ i, (x i)^(e i)

theorem sum_low (P : Polynomial K) (h : P.natDegree < Fintype.card K - 1) :
    ∑ t, P.eval t = 0 := by
  simp only [eval_eq_sum,Polynomial.sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum,FiniteField.sum_pow_lt_card_sub_one K i
    ((le_natDegree_of_mem_supp _ hi).trans_lt h),mul_zero]

theorem low_line (x v : Vec K d) (e : Powers d) (h : ∑ i, e i < Fintype.card K - 1) :
    ∑ t : K, mon e (x + t • v) = 0 := by
  let P : Fin d → Polynomial K := fun i => (C (x i) + X * C (v i))^(e i)
  have a : (∏ i, P i).natDegree ≤ ∑ i, e i := by
    apply (natDegree_prod_le _ _).trans
    apply sum_le_sum
    intro i _
    apply natDegree_pow_le.trans
    rw [natDegree_C_add]
    have z : (X * C (v i)).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans; simp
    exact (Nat.mul_le_mul_left (e i) z).trans_eq (Nat.mul_one _)
  convert sum_low _ (a.trans_lt h) using 1
  simp [P,eval_prod,mon]
  apply sum_congr rfl; intro t _;apply prod_congr rfl;intro i _;rw [mul_comm]

theorem turn (q : Fintype.card K = p^h) (e : Powers d) (b : Blank p h e)
    (v : 0 < p) (l : d+1 ≤ p) :
    ∃ j : ℕ, ∃ f : Powers d, (∑ k, f k) < Fintype.card K - 1 ∧
      ∀ x : Vec K d, (mon e x)^(p^j) = mon f x := by
  obtain ⟨i,j,g,u,w,r⟩ := b
  let f : Powers d := fun k => u k * p^j + w k
  refine ⟨j,f,?_,?_⟩
  · have t : 0 < p^i*p^j := by positivity
    have y (k) : f k ≤ p^i*p^j-1 := by
      have s := Nat.mul_le_mul_right (p^j) (show u k+1 ≤ p^i from (r k).1)
      rw [Nat.succ_mul] at s
      have := (r k).2.1
      unfold f
      omega
    have z : ∑ k, f k ≤ d*(p^i*p^j-1) := by
      simpa using sum_le_sum (s:=univ) (fun k _ => y k)
    rw [q,← g,pow_succ,pow_add]
    have a : 2 ≤ p := by
      by_contra! a
      have b : p=1 := by omega
      rw [b,one_pow] at q
      have := Fintype.one_lt_card (α:=K)
      omega
    have S : p^i*p^j-1+1 = p^i*p^j := by omega
    have T := Nat.mul_le_mul_right (p^i*p^j-1) (show d ≤ p by omega)
    have W := congrArg (fun n => p*n) S
    rw [Nat.mul_succ] at W
    rw [mul_comm (p^i*p^j) p]
    omega
  intro x
  rw [mon,mon,← prod_pow]
  apply prod_congr rfl
  intro k _
  rw [← pow_mul,(r k).2.2,add_mul,pow_add]
  have a : p^(i+1)*w k*p^j = Fintype.card K*w k := by
    rw [q,← g,show i+j+1 = (i+1)+j by omega,pow_add]
    ring
  rw [a,pow_mul _ (Fintype.card K),FiniteField.pow_card]
  simp [f,pow_add]

theorem blank_line (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h)
    (e : Powers d) (b : Blank p h e) (v : 0 < p) (l : d+1 ≤ p) (x y : Vec K d) :
    ∑ t : K, mon e (x + t • y) = 0 := by
  obtain ⟨j,f,u,z⟩ := turn q e b v l
  obtain ⟨c,t,hc,rfl⟩ := r
  apply (iterateFrobenius K c (t*j)).injective
  rw [map_zero,map_sum]
  simp only [iterateFrobenius_def,pow_mul c t j,z]
  exact low_line _ _ f u
