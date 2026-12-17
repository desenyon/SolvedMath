import Scale

/-! Both smaller tables have laws attaining half simultaneously
for every increasing weight. Every law on the avoiding table is supported
on red coordinates, as these are its only active elements. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ}

abbrev rows {V : Type} (G : Finset (Finset V)) (i : ↥G) := i.val

theorem b_table (d n : ℕ) : Table (rows (B d n)) :=
  original_table (b_closed d n) ⟨red d n,by simp [B],(0,none),by simp⟩

theorem p_table (d n : ℕ) : Table (rows (P d n)) :=
  original_table (p_closed d n) ⟨univ,mem_union_left _ full_low,(0,none),mem_univ _⟩

theorem b_ground (d n : ℕ) : ground (rows (B d n)) = red d n := by
  ext a
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := mem_biUnion.mp h
    have z := i.property
    change a ∈ i.val at e
    simp only [B,mem_insert,mem_singleton] at z
    rcases z with f|f
    · have := show a ∈ (∅:Finset (U d n)) from f ▸ e
      exact False.elim (notMem_empty _ this)
    exact f ▸ e
  intro h
  exact row_sub (rows (B d n)) ⟨red d n,by simp [B]⟩ h

theorem p_ground (d n : ℕ) : ground (rows (P d n)) = univ := by
  apply eq_univ_of_forall
  intro a
  exact row_sub (rows (P d n)) ⟨univ,mem_union_left _ full_low⟩ (mem_univ a)

theorem p_law (n : ℕ) (j : Fin d) :
    Common (rows (P d n)) (atom (0,some j)) := by
  apply (p_table d n).adjoin
  intro i
  have h := p_closed d n (single_p (0 : Index n) j) i.property
  rw [singleton_union] at h
  exact ⟨⟨_,h⟩,rfl⟩

theorem b_law (d n : ℕ) : Common (rows (B d n)) (atom (0,none)) := by
  have r : ((0,none) : U d n) ∈ red d n := by simp
  have k : ((0,none) : U d n) ∈ ground (rows (B d n)) := (b_ground d n).symm ▸ r
  refine ⟨⟨fun y => by unfold atom;split <;> norm_num,by simp [atom,k]⟩,?_⟩
  intro w h
  change 0 ≤ mean _ (atom (0,none)) (score _ w)
  rw [atom_mean k]
  let i : ↥(B d n) := ⟨∅,by simp [B]⟩
  let j : ↥(B d n) := ⟨red d n,by simp [B]⟩
  have ne : i ≠ j := fun e => red_ne d n (congrArg Subtype.val e.symm)
  have eq : (univ : Finset ↥(B d n)) = {i,j} := by
    ext a
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    have g := a.property
    simp only [B,mem_insert,mem_singleton] at g
    exact g.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have l : w i ≤ w j := h.inc (show rows _ i ⊆ rows _ j from empty_subset _)
  rw [score,eq,sum_pair ne]
  have si : sign (0,none) (rows (B d n) i) = -1 := by simp [i,sign,rows]
  have sj : sign (0,none) (rows (B d n) j) = 1 := by simp [j,sign,rows]
  rw [si,sj]
  push_cast
  linarith only [l]

theorem column_red (d : ℕ) (i : Index n) :
    (column (F d n) (i,none):ℝ) = redValue d n := by
  rw [red_count,redValue]
  push_cast
  rfl

theorem column_other (i : Index n) (j : Fin d) :
    (column (F d n) (i,some j):ℝ) = otherValue d n := by
  rw [ordinary_count,otherValue]
  push_cast
  rfl
end
end Frankl.Palette
