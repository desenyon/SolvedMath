import GraphEleven

/-! Instantiating the negative indicator lemma on eleven labels. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Order11
noncomputable section
open scoped Classical

namespace Board
variable (b : Board)

def way (d : Bool) : b.V → b.V → Prop := if d then rev b.r else b.r

def heavy (d : Bool) (k : ℕ) (s : List ℕ) (i : ℕ) : Prop :=
  k < ((firstNeighbors (b.way d) (b.x i)).filter (· ∈ s.toFinset.image b.x)).card

theorem hit (d : Bool) (k : ℕ) (s : List ℕ) (size : s.toFinset.card = 3*k+1)
    (ok : s.all (fun i => decide (i < 11)) = true) :
    none11 (b.heavy d k s) := by
  classical
  have bounds {i} (hi : i ∈ s.toFinset) : i < 11 :=
    of_decide_eq_true ((List.all_eq_true.mp ok) i (List.mem_toFinset.mp hi))
  have inj : Set.InjOn b.x s.toFinset :=
    fun _ hi _ hj h => b.inj (bounds hi) (bounds hj) h
  have n : (s.toFinset.image b.x).card = 3*k+1 := (card_image_of_injOn inj).trans size
  have f : Reflects (b.way d) := by
    cases d
    · exact b.pack.reflects
    exact b.pack.reflects.reverse
  exact b.label (fun v =>
    k < ((firstNeighbors (b.way d) v).filter (· ∈ s.toFinset.image b.x)).card)
    (Nine.hits f _ k n)

def zeros (P : ℕ → Prop) : List ℕ → Prop
  | [] => False
  | j::l => ¬P j → zeros P l

theorem zeros_of_exists {P : ℕ → Prop} {l : List ℕ} (h : ∃ i ∈ l, P i) : zeros P l := by
  induction l with
  | nil => simp at h
  | cons j s ih =>
    intro nh
    apply ih
    obtain ⟨i,hi,p⟩ := h
    exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun e => nh (e ▸ p)),p⟩

theorem cost (d : Bool) (k : ℕ) (s : List ℕ) (i : ℕ) (exc : List ℕ)
    (len : exc.length = k) (h : b.heavy d k s i) :
    zeros (fun j => b.way d (b.x i) (b.x j)) (s.filter (fun j => !(exc.contains j))) := by
  classical
  apply zeros_of_exists
  by_contra! hn
  have sub : (firstNeighbors (b.way d) (b.x i)).filter (· ∈ s.toFinset.image b.x)
      ⊆ exc.toFinset.image b.x := by
    intro v hv
    obtain ⟨ev,m⟩ := mem_filter.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨j,?_,rfl⟩
    by_contra no
    have t : j ∈ s.filter (fun z => !(exc.contains z)) := by
      simpa using And.intro (List.mem_toFinset.mp hj) (mt List.mem_toFinset.mpr no)
    exact hn j t (mem_firstNeighbors.mp ev)
  have le := (card_le_card sub).trans (card_image_le.trans exc.toFinset_card_le)
  rw [len] at le
  exact (not_lt.mpr le) h

end Board
end
end Triangle.Strict.Order11
