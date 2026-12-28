module
public import N.Profile

@[expose] public section
noncomputable section
namespace Binary
open Module Set
open scoped Classical

variable {V : Type}

def Layers (M : Matroid V) (S : Set V) (k : ℕ) :=
  ∃ A : Fin k → Set V, (∀ i, M.Indep (A i)) ∧ Covers S A

theorem extend {M : Matroid V} {S I : Set V} {k : ℕ} (h : M.Indep I)
    (l : Layers M (S \ I) k) : Layers M S (k+1) := by
  obtain ⟨A,a,b⟩ := l
  refine ⟨Fin.cons I A,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => simpa using a j
  intro x hx
  by_cases e : x ∈ I
  · exact ⟨0,e⟩
  obtain ⟨i,g⟩ := b x ⟨hx,e⟩
  exact ⟨i.succ,by simpa using g⟩

variable [AddCommGroup V] [Module F V] [Finite V] {S : Set V}

theorem step_card {I : Set V} (h : (geom V).IsBasis I S) :
    S.ncard + 1 ≤ 2^I.ncard := by
  have a := subset_size h.subset_ground
  rwa [h.eRk_eq_encard] at a

theorem clear_small (s : S ⊆ (geom V).E) (k : ℕ) (h : S.ncard ≤ k) :
    Layers (geom V) S k := by
  induction k generalizing S with
  | zero =>
    have z := (Set.ncard_eq_zero (Set.toFinite S)).mp (Nat.eq_zero_of_le_zero h)
    subst S
    exact ⟨Fin.elim0,fun i => i.elim0,fun _ h => h.elim⟩
  | succ k ih =>
    obtain ⟨I,g⟩ := (geom V).exists_isBasis S s
    apply extend g.indep
    apply ih (fun _ a => s a.1)
    have u := Set.ncard_sdiff_add_ncard_of_subset g.subset
    have e := step_card g
    by_cases b : I.ncard = 0
    · rw [b,pow_zero] at e
      omega
    omega

theorem greedy (s : S ⊆ (geom V).E) (a b : ℕ)
    (h : S.ncard ≤ a*(b+1) + 2^b) : Layers (geom V) S (a+2^b) := by
  induction a generalizing S with
  | zero =>
    rw [zero_mul,zero_add] at h
    rw [zero_add]
    exact clear_small s _ h
  | succ a ih =>
    obtain ⟨I,g⟩ := (geom V).exists_isBasis S s
    rw [Nat.succ_add]
    apply extend g.indep
    apply ih (fun _ v => s v.1)
    have z := step_card g
    have u := Set.ncard_sdiff_add_ncard_of_subset g.subset
    rw [Nat.succ_mul] at h
    by_cases w : I.ncard ≤ b
    · have e := Nat.pow_le_pow_right (by decide : 0 < 2) w
      omega
    omega
