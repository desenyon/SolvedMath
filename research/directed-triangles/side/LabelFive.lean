import Atlas

/-! Construct the labeling used by the finite verification from an
internal fork and the two remaining vertices, with no restriction on
the number of vertices outside U. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y u v w z t : V} {p q : V → ℤ} {a : ℤ}

omit [Fintype V] in
theorem sort_two (hr : IsOriented r) {A : Finset V} (n : A.card = 2) :
    ∃ u v, A = {u,v} ∧ ¬r v u := by
  obtain ⟨i,j,_,e⟩ := card_eq_two.mp n
  by_cases ji : r j i
  · exact ⟨j,i,e.trans (pair_comm i j),hr.asymmetric ji⟩
  exact ⟨i,j,e,ji⟩

theorem choose_labels (h : Single r x y) (k : Packed r) (n : (firstNeighbors r y).card = 5) :
    ∃ u v w z t, firstNeighbors r y = {u,v,w,z,t} ∧
      r u w ∧ r v w ∧ ¬r v u ∧ ¬r t z := by
  obtain ⟨w,hw,m⟩ := h.fork k
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq m
  obtain ⟨u,v,e,vu⟩ := sort_two k.oriented sz
  have uv : u ≠ v := by intro he; simp [e,he] at sz
  have mu : u ∈ A := e.symm ▸ mem_insert_self _ _
  have mv : v ∈ A := by simp [e]
  obtain ⟨hu,uw⟩ := mem_filter.mp (sub mu)
  obtain ⟨hv,vw⟩ := mem_filter.mp (sub mv)
  have small : ({u,v,w} : Finset V) ⊆ firstNeighbors r y := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have three : ({u,v,w} : Finset V).card = 3 := by
    simp [uv,different k.oriented uw,different k.oriented vw]
  have two : (firstNeighbors r y \ {u,v,w}).card = 2 := by
    rw [card_sdiff_of_subset small,n,three]
  obtain ⟨z,t,eq,tz⟩ := sort_two k.oriented two
  refine ⟨u,v,w,z,t,?_,uw,vw,vu,tz⟩
  calc
    firstNeighbors r y = {u,v,w} ∪ (firstNeighbors r y \ {u,v,w}) :=
      (union_sdiff_of_subset small).symm
    _ = {u,v,w,z,t} := by rw [eq];ext i;simp only [mem_union,mem_insert,mem_singleton]; tauto

def direction (r : V → V → Prop) (u v : V) : Way :=
  if r u v then .send else if r v u then .receive else .blank

omit [Fintype V] in
theorem dir_forward (r : V → V → Prop) (u v : V) :
    forward (direction r u v) = true ↔ r u v := by
  by_cases e : r u v <;> by_cases f : r v u <;> simp [forward,direction,e,f]

omit [Fintype V] in
theorem dir_backward (hr : IsOriented r) (u v : V) :
    backward (direction r u v) = true ↔ r v u := by
  by_cases e : r u v
  · simp [backward,direction,e,hr.asymmetric e]
  by_cases f : r v u <;> simp [backward,direction,e,f]

def placed (r : V → V → Prop) (u v w z t : V) :=
  face (decide (r u v)) (decide (r z t)) (direction r u z) (direction r u t)
    (direction r v z) (direction r v t) (direction r w z) (direction r w t)

omit [Fintype V] in
theorem placed_edges (hr : IsOriented r) (uw : r u w) (vw : r v w) (vu : ¬r v u) (tz : ¬r t z)
    (i j : K) : placed r u v w z t i j = true ↔ r (five u v w z t i) (five u v w z t j) := by
  rcases exhaustive i with rfl|rfl|rfl|rfl|rfl <;>
    rcases exhaustive j with rfl|rfl|rfl|rfl|rfl <;>
    simp [placed,face,five,dir_forward,dir_backward hr,hr.loopless,hr.asymmetric uw,
      hr.asymmetric vw,vu,tz,uw,vw]

def place (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (n : (firstNeighbors r y).card = 5) (cover : firstNeighbors r y = {u,v,w,z,t})
    (uw : r u w) (vw : r v w) (vu : ¬r v u) (tz : ¬r t z) :
    Problem r x y p q a (placed r u v w z t) := by
  let f := five u v w z t
  have fullImage : univ.image f = firstNeighbors r y := by
    rw [cover]
    ext i
    simp only [Finset.mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      rcases exhaustive j with rfl|rfl|rfl|rfl|rfl <;> simp [f,five]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  have inj : Function.Injective f := by
    rw [← Set.injOn_univ,← coe_univ]
    apply injOn_of_card_image_eq
    rw [fullImage,n,card_fin]
  refine ⟨⟨f,inj,?_,placed_edges k.oriented uw vw vu tz⟩,h,k,l⟩
  intro i
  have e : i ∈ firstNeighbors r y ↔ r y i := mem_firstNeighbors
  rw [← e,← fullImage,Finset.mem_image]
  simp

end
end Triangle.Strict.Five
