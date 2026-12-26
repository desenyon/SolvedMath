module
public import Best.Reference

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ} {a x : Fin k → ℝ} (D : Table a x n)

def support (σ : Order n) (i : Fin n) := univ.image (owner D σ i)
def window (σ : Order n) (i b : Fin n) := insert i (insert b (support D σ i ∪ support D σ b))

theorem support_card (σ : Order n) (i : Fin n) : (support D σ i).card ≤ k :=
  card_image_le.trans (by simp)

theorem window_card (σ : Order n) (i b : Fin n) : (window D σ i b).card ≤ k+k+2 := by
  unfold window
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (support_card D σ i) (support_card D σ b))) 1)) 1)

theorem support_mem (σ : Order n) {i : Fin n} (hi : i ∈ D.M) (j : Fin n)
    (h : 0 < D.A i j) : σ.symm j ∈ support D σ i := by
  obtain ⟨t,rfl⟩ := D.cover i hi _ h
  exact mem_image.mpr ⟨t,mem_univ _,rfl⟩

theorem available_pair {π σ : Order n} {i b : Fin n} (hi : i ∈ D.M)
    (h : lastTwo (window D σ i b) i b π) {u : Fin n} (hu : u ∈ D.M)
    (hu' : u = i ∨ u = b) {j : Fin n} (hj : 0 < D.A u j)
    (hj' : j ∈ available D π i σ) : j = σ i ∨ j = σ b := by
  have hjw : σ.symm j ∈ window D σ i b := by
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr ?_))
    have hs := support_mem D σ hu j hj
    rcases hu' with rfl|rfl
    · exact Or.inl hs
    · exact Or.inr hs
  by_contra! hn
  exact (mem_available D π σ i _).mp hj' ⟨hi,h.2 _ hjw
    (fun e => hn.1 (by rw [←e,apply_symm_apply]))
    (fun e => hn.2 (by rw [←e,apply_symm_apply]))⟩

theorem ref_pair {π σ : Order n} {i b : Fin n} (hi : i ∈ D.M)
    (h : lastTwo (window D σ i b) i b π) :
    ref D π σ i = D.score i (σ i) / (D.score i (σ i) + D.score i (σ b)) := by
  have hne : i ≠ b := fun e => h.1.ne (congrArg π e)
  have hh : ({σ i,σ b} : Finset _) ⊆ available D π i σ := by
    simp [insert_subset_iff,used,h.1.not_gt]
  have he : (∑ j ∈ ({σ i,σ b} : Finset _), D.score i j) = denom D π σ i := by
    refine sum_subset hh ?_
    intro j hj hn
    apply D.outside i hi
    by_contra hno
    exact hn (by simpa using available_pair D hi h hi (Or.inl rfl) (lt_of_le_of_ne (D.nn i j) (Ne.symm hno)) hj)
  rw [sum_pair (σ.injective.ne hne)] at he
  rw [ref,he]

theorem free_later {π σ τ : Order n} {i u : Fin n} (hi : i ∈ D.M)
    (hτ : τ ∈ block (live D) (past D π i) σ) (hu : u ∉ past D π i) :
    τ u ∈ available D π i σ := by
  rw [←same_available D π σ τ i (mem_filter.mp hτ).2,mem_available,used,symm_apply_apply]
  exact fun h => hu ((past_mark D π hi).mpr (Or.inr h.2))

theorem options {π σ τ : Order n} {i b : Fin n} (hi : i ∈ D.M)
    (h : lastTwo (window D σ i b) i b π)
    (hτ : τ ∈ block (live D) (past D π i) σ) :
    (τ i = σ i ∧ τ b = σ b) ∨ (τ i = σ b ∧ τ b = σ i) := by
  have ht := (live_iff D τ).mp (mem_filter.mp hτ).1
  have hu := available_pair D hi h hi (Or.inl rfl) (ht i)
    (free_later D hi hτ (u:=i) (by simp [past]))
  have hb : τ b = σ i ∨ τ b = σ b := by
    by_cases hbm : b ∈ D.M
    · exact available_pair D hi h hbm (Or.inr rfl) (ht b)
        (free_later D hi hτ (u:=b) (by simp [past_mark D π hi,hbm,h.1.not_gt]))
    · exact Or.inr ((hist_eq _ _ _).mp (mem_filter.mp hτ).2 b
        ((past_mark D π hi).mpr (Or.inl hbm)))
  have hn : τ i ≠ τ b := τ.injective.ne (fun e => h.1.ne (congrArg π e))
  rcases hu with h1|h1 <;> rcases hb with h2|h2
  · exact (hn (h1.trans h2.symm)).elim
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h1,h2⟩
  · exact (hn (h1.trans h2.symm)).elim

theorem act_only {π σ : Order n} {i b : Fin n} (hσ : σ ∈ live D) (hi : i ∈ D.M)
    (h : lastTwo (window D σ i b) i b π) (stop : b ∉ D.M ∨ D.A b (σ i) = 0) :
    act D π σ i = 1 := by
  have he : block (live D) (insert i (past D π i)) σ = block (live D) (past D π i) σ := by
    rw [block_insert]
    refine filter_true_of_mem ?_
    intro τ hτ
    rcases options D hi h hτ with ht|ht
    · exact ht.1
    rcases stop with hb|hb
    · have he := (hist_eq _ _ _).mp (mem_filter.mp hτ).2 b
        ((past_mark D π hi).mpr (Or.inl hb))
      exact (h.1.ne (congrArg π (σ.injective (ht.2.symm.trans he)))).elim
    · have hp := (live_iff D τ).mp (mem_filter.mp hτ).1 b
      rw [ht.2,hb] at hp; exact (lt_irrefl _ hp).elim
  have hp := total_pos _ _ (live_weight D) (past D π i) hσ
  unfold act chance total
  rw [he]
  exact div_self hp.ne'
end Best
