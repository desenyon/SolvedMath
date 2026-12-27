module
public import M.Bonus

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real

structure Plan (I : Type) where
  row : I → I
  prev : I → I
  key : I → I
  compatible : ∀ a b, a ≠ b → row a = row b → prev a ≠ row a → prev b ≠ row b →
    key a = key b ∧ prev a ≠ prev b

variable {I : Type} [Fintype I] [LinearOrder I]
namespace Plan
variable (A : Plan I)

def test (a : I) (τ σ : Perm I) (i j : I) : ℝ :=
  if A.row a = i then signal i (A.prev a) (A.key a) a τ σ j else 0

omit [Fintype I] in
theorem test_spec {τ σ : Perm I} {i j a : I} (h : A.test a τ σ i j ≠ 0) :
    A.row a = i ∧ A.prev a ≠ A.row a ∧ σ (A.prev a) = A.key a ∧ A.test a τ σ i j = 1 := by
  unfold test signal at *
  split at h
  next e =>
    split at h
    next q =>
      refine ⟨e,?_,q.2.1,by simp [e,q.1,q.2.1,q.2.2.1,q.2.2.2]⟩
      rw [e]
      exact fun he => q.1.ne (congrArg τ he)
    next => contradiction
  next => contradiction

theorem tests_binary (τ σ : Perm I) (i j : I) :
    (∑ a, A.test a τ σ i j) = 0 ∨ (∑ a, A.test a τ σ i j) = 1 := by
  by_cases h : ∀ a, A.test a τ σ i j = 0
  · exact Or.inl (sum_eq_zero fun a _ => h a)
  push Not at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨e,u,v,w⟩ := A.test_spec ha
  right
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · exact w
  intro b _ hba
  by_contra hb
  obtain ⟨e',u',v',_⟩ := A.test_spec hb
  obtain ⟨he,hne⟩ := A.compatible b a hba (e'.trans e.symm) u' u
  exact hne (σ.injective (v'.trans (he.trans v.symm)))

def bets (τ : Perm I) : Bet τ where
  d σ i j := ∑ a, A.test a τ σ i j
  binary := A.tests_binary τ
  causal := by
    intro σ ρ i h j
    apply sum_congr rfl
    intro a _
    simp only [test,signal_past h]

theorem allocate (L : Law I) (i : I) :
    L.reward A.bets i = ∑ a, if A.row a = i then
      L.bonus i (A.prev a) (A.key a) a else 0 := by
  simp only [Law.reward,bets,gain_sum,mean_sum,Law.avg_sum]
  apply sum_congr rfl
  intro a _
  by_cases e : A.row a = i
  · unfold test; simp only [e,ite_true,Law.bonus]
  · simp [test,e,gain,mean_const,Law.avg_const]

theorem aggregate (L : Law I) :
    ∑ i, L.reward A.bets i = ∑ a, L.bonus (A.row a) (A.prev a) (A.key a) a := by
  simp only [A.allocate]
  rw [sum_comm]
  simp

end Plan

theorem Law.inactive (L : Law I) (i x y : I) : L.bonus i i x y = 0 := by
  simp [bonus,gain,signal,mean_const,avg_const]

end Modulus
