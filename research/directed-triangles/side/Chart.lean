import Columns

/-! Label the five successors. A label refers to a genuine vertex,
and an incidence word is read from actual arcs at one vertex in L. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ} {g : Diagram}

structure Chart (r : V → V → Prop) (y : V) (g : Diagram) where
  atV : K → V
  inj : Function.Injective atV
  onto : ∀ v, r y v ↔ ∃ j, atV j = v
  edges : ∀ i j, g i j = true ↔ r (atV i) (atV j)

structure Problem (r : V → V → Prop) (x y : V) (p q : V → ℤ) (a : ℤ) (g : Diagram)
    extends Chart r y g where
  one : Single r x y
  pack : Packed r
  lev : Levels r p q a

namespace Chart
variable (b : Chart r y g)

def targets (m : Mask) : Finset V := (univ.filter fun i => m i = true).image b.atV

def word (v : V) : Word := fun i =>
  if r v (b.atV i) then .send else if r (b.atV i) v then .receive else .blank

omit [Fintype V] in
theorem member (i : K) : r y (b.atV i) := (b.onto _).mpr ⟨i,rfl⟩

omit [Fintype V] in
theorem mem_targets {v : V} {m : Mask} :
    v ∈ b.targets m ↔ ∃ i, m i = true ∧ b.atV i = v := by
  simp [targets]

omit [Fintype V] in
theorem label_in (m : Mask) (j : K) : b.atV j ∈ b.targets m ↔ m j = true := by
  simp [b.mem_targets,b.inj.eq_iff]

theorem sub (m : Mask) : b.targets m ⊆ firstNeighbors r y := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := b.mem_targets.mp hv
  exact mem_firstNeighbors.mpr (b.member i)

theorem all_eq : b.targets full = firstNeighbors r y := by
  ext v
  simp [b.mem_targets,full,b.onto]

omit [Fintype V] in
theorem singleton_eq (i : K) : b.targets (singleton i) = {b.atV i} := by
  ext v
  simp [b.mem_targets,singleton,eq_comm]

theorem compl_eq (m : Mask) : b.targets (compl m) = firstNeighbors r y \ b.targets m := by
  ext v
  rw [mem_sdiff,mem_firstNeighbors,b.onto]
  constructor
  · intro h
    obtain ⟨i,mi,rfl⟩ := b.mem_targets.mp h
    exact ⟨⟨i,rfl⟩,fun t => by simp [compl,(b.label_in m i).mp t] at mi⟩
  rintro ⟨⟨i,rfl⟩,n⟩
  rw [b.label_in] at n ⊢
  simpa [compl] using n

omit [Fintype V] in
@[simp] theorem sends_iff (i : K) (v : V) :
    sends (b.word v) i ↔ r v (b.atV i) := by
  by_cases h : r v (b.atV i)
  · simp [sends,word,h]
  by_cases e : r (b.atV i) v <;> simp [sends,word,h,e]

omit [Fintype V] in
theorem receives_iff (hr : IsOriented r) (i : K) (v : V) :
    receives (b.word v) i ↔ r (b.atV i) v := by
  by_cases h : r (b.atV i) v
  · simp [receives,word,h,hr.asymmetric h]
  by_cases e : r v (b.atV i) <;> simp [receives,word,h,e]

omit [Fintype V] in
theorem legal_word (hr : IsOriented r) (nf : ¬HasTriangle r) (v : V) :
    legal g (b.word v) = true := by
  rw [legal,every_iff]
  intro i
  by_cases e : sends (b.word v) i = true
  · simp only [e,Bool.not_true,Bool.false_or,every_iff]
    intro j
    by_cases ij : g i j = true
    · have n : ¬receives (b.word v) j = true := fun jv => nf
        ⟨v,_,_,(b.sends_iff i v).mp e,(b.edges i j).mp ij,(b.receives_iff hr j v).mp jv⟩
      simp [n]
    simp [ij]
  simp [e]

theorem out_eq (i : K) : b.targets (g i) = localOut r y (b.atV i) := by
  ext v
  rw [b.mem_targets,mem_localOut,b.onto]
  constructor
  · rintro ⟨j,ij,rfl⟩
    exact ⟨(b.edges i j).mp ij,j,rfl⟩
  rintro ⟨e,j,rfl⟩
  exact ⟨j,(b.edges i j).mpr e,rfl⟩

end Chart
end
end Triangle.Strict.Five
