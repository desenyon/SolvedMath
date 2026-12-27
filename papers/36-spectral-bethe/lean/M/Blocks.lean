module
public import M.Theorem

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Real Spectral Finset Equiv
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [DecidableEq I]

def diagTuple (a : I → I → ℝ) (i : I) : Sq I := diagonal fun j => (a i j:ℂ)

theorem diagonal_formula (a : I → I → ℝ) :
    mixed (diagTuple a) = ↑(∑ σ : Perm I, ∏ i, a i (σ i)) := by
  rw [mixed_eq,disc,Complex.ofReal_sum]
  apply sum_congr rfl
  intro τ _
  rw [sum_eq_single τ]
  · simp only [diagTuple,diagonal_apply_eq,← mul_assoc,sign_sq,one_mul,Complex.ofReal_prod]
  · intro σ _ h
    have : ∃ i, σ i ≠ τ i := by
      by_contra! e;exact h (Equiv.ext e)
    obtain ⟨i,hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simp [diagTuple,hi]),mul_zero]
  · simp

def blocks (J : Type*) [DecidableEq J] (i j : J × Bool) : ℝ :=
  if i.1 = j.1 then 1/2 else 0

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem blocks_row (i : J × Bool) : Simplex (blocks J i) := by
  constructor
  · intro j;unfold blocks;split <;> norm_num
  rw [Fintype.sum_prod_type,sum_eq_single i.1]
  · norm_num [Fintype.sum_bool,blocks]
  · intro j _ h;simp [blocks,Ne.symm h]
  · simp

omit [Fintype J] in
theorem blocks_pair (i : J × Bool) : pair (blocks J i) := by
  refine ⟨(i.1,true),(i.1,false),by simp,by simp [blocks],by simp [blocks],?_⟩
  rintro ⟨j,b⟩ h h'
  cases b <;> simp_all [blocks,Ne.symm]

theorem blocks_state (i : J × Bool) : State (diagTuple (blocks J) i) := by
  have u : Orth (1 : Sq (J × Bool)) := by simp [Orth]
  simpa [rep,diagTuple] using u.state (blocks_row i)

def toggle {J : Type*} (b : J → Bool) : Perm (J × Bool) where
  toFun i := (i.1,xor i.2 (b i.1))
  invFun i := (i.1,xor i.2 (b i.1))
  left_inv i := by cases i with | mk j k => cases k <;> cases e : b j <;> simp
  right_inv i := by cases i with | mk j k => cases k <;> cases e : b j <;> simp

omit [Fintype J] [DecidableEq J] in
theorem toggle_inj : Function.Injective (toggle (J:=J)) := by
  intro a b e
  funext j
  simpa [toggle] using congrArg (fun f : Perm (J × Bool) => (f (j,false)).2) e

omit [Fintype J] [DecidableEq J] in
theorem toggle_of_fst (σ : Perm (J × Bool)) (h : ∀ i, (σ i).1 = i.1) :
    σ ∈ Set.range toggle := by
  refine ⟨fun j => (σ (j,false)).2,Equiv.ext ?_⟩
  rintro ⟨j,b⟩
  apply Prod.ext
  · exact (h (j,b)).symm
  cases b
  · simp [toggle]
  · have ne : (σ (j,true)).2 ≠ (σ (j,false)).2 := by
      intro e
      have q := σ.injective (Prod.ext ((h (j,true)).trans (h (j,false)).symm) e)
      simp at q
    simp [toggle]
    cases g : (σ (j,true)).2 <;> cases f : (σ (j,false)).2 <;> simp_all

theorem blocks_mixed (J : Type*) [Fintype J] [DecidableEq J] :
    mixed (diagTuple (blocks J)) = ↑((1/2:ℝ)^Fintype.card J) := by
  rw [diagonal_formula]
  congr 1
  have k : ∑ σ : Perm (J × Bool), ∏ i, blocks J i (σ i) =
      ∑ _b : J → Bool, (1/2:ℝ)^(2*Fintype.card J) := by
    symm
    apply Fintype.sum_of_injective toggle toggle_inj
    · intro σ h
      have l : ∃ i, (σ i).1 ≠ i.1 := by
        by_contra! hn
        exact h (toggle_of_fst σ hn)
      obtain ⟨i,hi⟩ := l
      exact prod_eq_zero (mem_univ i) (by simp [blocks,Ne.symm hi])
    intro b
    simp [blocks,toggle,Fintype.card_prod,Nat.mul_comm]
  rw [k,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,pow_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem blocks_factor (i : J × Bool) : factor (blocks J i) = 1/2 := by
  unfold factor
  rw [Fintype.prod_prod_type,prod_eq_single i.1]
  · simp only [Fintype.prod_bool,blocks,ite_true]
    rw [show (1:ℝ)-1/2=1/2 by norm_num,← sq,← sqrt_eq_rpow,sq_sqrt (by norm_num)]
  · intro j _ h;simp [blocks,Ne.symm h]
  · simp

theorem blocks_attain (J : Type*) [Fintype J] [DecidableEq J] :
    (mixed (diagTuple (blocks J))).re =
      (√2)^Fintype.card (J × Bool) * ∏ i, factor (blocks J i) := by
  simp only [blocks_mixed,Complex.ofReal_re,blocks_factor,prod_const,card_univ,Fintype.card_prod,
    Fintype.card_bool]
  rw [← mul_pow,Nat.mul_comm,pow_mul,mul_pow,sq_sqrt (by norm_num)]
  norm_num
end Bethe
