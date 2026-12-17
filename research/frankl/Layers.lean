import Crossings

/-! A version of decomposition into superlevel sets for any property
closed under nonnegative linear combinations of increasing weights. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w u v : X → ℝ} {d : ℝ}

def layer (u v : X → ℝ) (d : ℝ) := fun i => u i + d * v i

omit [Fintype X] [DecidableEq V] in
theorem Mass.add_layer (a : Mass r u) (b : Mass r v) (k : 0 ≤ d) : Mass r (layer u v d) :=
  ⟨fun i => add_nonneg (a.pos i) (mul_nonneg k (b.pos i)),
    fun _ _ s => add_le_add (a.inc s) (mul_le_mul_of_nonneg_left (b.inc s) k)⟩

def positiveRows (w : X → ℝ) := univ.filter fun i => 0 < w i

omit [DecidableEq V] in
theorem Mass.peel (h : Mass r w) (ne : (positiveRows w).Nonempty) :
    ∃ d, 0 < d ∧ ∃ v, Mass r v ∧ positiveRows v ⊂ positiveRows w ∧
      UpperRows r (positiveRows w) ∧ w = layer v (mark (positiveRows w)) d := by
  let S := positiveRows w
  have mem i : i ∈ S ↔ 0 < w i := by simp [S,positiveRows]
  have upper : UpperRows r S := fun i j hi s => (mem j).mpr (((mem i).mp hi).trans_le (h.inc s))
  obtain ⟨a,ha,m⟩ := exists_min_image S w ne
  let v (i : X) := w i - w a * mark S i
  have e (i) (hi : i ∈ S) : v i = w i - w a := by simp [v,mark,hi]
  have f (i) (hi : i ∉ S) : v i = 0 := by
    have z := le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (h.pos i)
    simp [v,mark,hi,z]
  have pos (i) : 0 ≤ v i := by
    by_cases hi : i ∈ S
    · rw [e i hi]
      exact sub_nonneg.mpr (m i hi)
    exact (f i hi).ge
  have a' : Mass r v := by
    refine ⟨pos,?_⟩
    intro i j ij
    by_cases k : i ∈ S
    · rw [e i k,e j (upper k ij)]
      exact sub_le_sub (h.inc ij) le_rfl
    rw [f i k]
    exact pos j
  have sub : positiveRows v ⊂ S := by
    constructor
    · intro i hi
      by_contra n
      exact (mem_filter.mp hi).2.ne' (f i n)
    intro k
    have q := (mem_filter.mp (k ha)).2
    rw [e a ha,sub_self] at q
    exact lt_irrefl _ q
  refine ⟨w a,(mem a).mp ha,v,a',sub,upper,?_⟩
  funext i
  exact (sub_add_cancel (w i) (w a * mark S i)).symm

omit [DecidableEq V] in
theorem by_layers (P : (X → ℝ) → Prop)
    (base : ∀ s, UpperRows r s → P (mark s))
    (add : ∀ u v d, Mass r u → Mass r v → 0 ≤ d → P u → P v → P (layer u v d))
    (w : X → ℝ) (h : Mass r w) : P w := by
  by_cases ne : (positiveRows w).Nonempty
  · obtain ⟨d,k,v,m,s,t,e⟩ := h.peel ne
    have ih := by_layers P base add v m
    exact e.symm ▸ add v _ d m (marked_mass t) k.le ih (base _ t)
  have z : w = mark ∅ := by
    funext i
    have q : w i ≤ 0 := le_of_not_gt fun g => ne ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
    simpa [mark] using le_antisymm q (h.pos i)
  rw [z]
  exact base _ (fun _ _ a => False.elim (notMem_empty _ a))
termination_by (positiveRows w).card
decreasing_by exact card_lt_card s
end
end Frankl
