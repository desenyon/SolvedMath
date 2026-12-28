module
public import Joint

@[expose] public section
noncomputable section
namespace Independent
open Set
variable {α : Type} {M : Matroid α}

def paving (M : Matroid α) : Prop :=
  ∀ B, M.IsBase B → ∀ I ⊆ M.E, I.ncard < B.ncard → M.Indep I

theorem rank (h : paving M) : Joint.Paving M := by
  obtain ⟨B,b⟩ := M.exists_isBase
  intro I t l
  exact h B b I t (by rw [ncard_def B,b.encard_eq_eRank]; exact l)

def colorable (M : Matroid α) (D : Set α) (k : ℕ) : Prop :=
  ∃ f : α → Fin k, ∀ i, M.Indep (D ∩ f ⁻¹' {i})

theorem class_diff (E X : Set α) {k : ℕ} (c : α → Fin k) (i : Fin k) :
    (E ∩ c ⁻¹' {i}) \ X = {x ∈ E \ X | c x = i} := by
  ext
  simp only [mem_sdiff,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_ofPred_eq]
  tauto

theorem coloring (α : Type) [Finite α] (k : ℕ) (hk : 0 < k) :
    (∀ (M N : Matroid α) (S T : Set α), S ⊆ M.E → T ⊆ N.E →
      (∀ I ⊆ S, k * I.ncard < max S.ncard T.ncard → M.Indep I) →
      (∀ I ⊆ T, k * I.ncard < max S.ncard T.ncard → N.Indep I) →
      colorable M S k → colorable N T k →
      ∃ f : α → Fin k, ∀ i, M.Indep (S ∩ f ⁻¹' {i}) ∧ N.Indep (T ∩ f ⁻¹' {i})) ∧
    (∀ M N : Matroid α, M.E = N.E → paving M → paving N →
      colorable M M.E k → colorable N N.E k →
      ∃ f : α → Fin k, ∀ i, M.Indep (M.E ∩ f ⁻¹' {i}) ∧ N.Indep (M.E ∩ f ⁻¹' {i})) ∧
    (∀ (M : Matroid α) (X Y : Set α), X ⊆ M.E → Y ⊆ M.E → paving M →
      colorable M (M.E \ X) k → colorable M (M.E \ Y) k →
      ∃ f : α → Fin k, ∀ i, M.Indep ((M.E ∩ f ⁻¹' {i}) \ X) ∧
        M.Indep ((M.E ∩ f ⁻¹' {i}) \ Y)) := by
  refine ⟨?_,?_,?_⟩
  · rintro M N S T _ _ a b ⟨x,h⟩ ⟨y,g⟩
    obtain ⟨c,u,v⟩ := Joint.synchronize hk a b (x := x) (y := y) h g
    exact ⟨c,fun i => ⟨u i,v i⟩⟩
  · rintro M N e p q ⟨x,h⟩ hy
    rw [← e] at hy
    obtain ⟨y,g⟩ := hy
    obtain ⟨c,u,v⟩ := Joint.pair hk (rank p) (rank q) (x := x) (y := y) h g e
    exact ⟨c,fun i => ⟨u i,v i⟩⟩
  rintro M X Y _ _ p ⟨x,h⟩ ⟨y,g⟩
  obtain ⟨c,u,v⟩ := Joint.coherent hk (rank p) (S := M.E \ X) (T := M.E \ Y)
    sdiff_subset sdiff_subset (x := x) (y := y) h g
  exact ⟨c,fun i => by rw [class_diff,class_diff]; exact ⟨u i,v i⟩⟩
