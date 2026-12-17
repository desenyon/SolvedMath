import Descent.Project

/-! Select an induced quotient of minimum nontrivial order. A homogeneous
set in this quotient would permit a further contraction. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S T U D : Finset V}
  {g f : V → V} {d : ℕ} {x y z w : V}


/-- Any two members have the same relation to every outsider in S. -/
def Homogeneous (r : V → V → Prop) (S D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ S, z ∉ D → ((r x z ↔ r y z) ∧ (r z x ↔ r z y))

def PrimeSet (r : V → V → Prop) (S : Finset V) : Prop :=
  ∀ D ⊆ S, 2 ≤ D.card → Homogeneous r S D → S ⊆ D

structure Collapse (r : V → V → Prop) (T S : Finset V) (g : V → V) : Prop where
  sub : S ⊆ T
  group : ∀ x ∈ T, g x ∈ S
  fixed : ∀ x ∈ S, g x = x
  cross : ∀ x ∈ T, ∀ y ∈ T, g x ≠ g y → (r x y ↔ r (g x) (g y))

omit [Fintype V] in
theorem Collapse.compose (h : Collapse r T S g) (k : Collapse r S U f) :
    Collapse r T U (f ∘ g) := by
  refine ⟨k.sub.trans h.sub,fun x hx => k.group _ (h.group x hx),?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,h.fixed _ (k.sub hx),k.fixed _ hx]
  intro x hx y hy ne
  exact (h.cross x hx y hy (fun eq => ne (congrArg f eq))).trans
    (k.cross _ (h.group _ hx) _ (h.group _ hy) ne)

theorem Collapse.project (h : Collapse r T S g) (k : ActiveCore r d T) :
    Projection r d T g r S := by
  refine ⟨k,k.hr,h.group,?_,h.cross⟩
  exact fun i hi => ⟨i,mem_part.mpr ⟨h.sub hi,h.fixed i hi⟩⟩

omit [Fintype V] in
theorem contract (hs : D ⊆ S) (hd : 2 ≤ D.card) (hm : Homogeneous r S D)
    (hn : ¬ S ⊆ D) : ∃ U, 2 ≤ U.card ∧ U.card < S.card ∧ ∃ f, Collapse r S U f := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  let U := insert a (S \ D)
  let f := fun x => if x ∈ D then a else x
  have hc : U.card = (S.card-D.card)+1 := by
    unfold U
    rw [card_insert_of_notMem (by simp [ha]),card_sdiff_of_subset hs]
  have := card_lt_card (show D ⊂ S from ⟨hs,hn⟩)
  refine ⟨U,by omega,by omega,f,insert_subset (hs ha) sdiff_subset,?_,?_,?_⟩
  · intro x hx
    by_cases he : x ∈ D
    · simp [f,U,he]
    simp [f,U,he,hx]
  · intro x hx
    rcases mem_insert.mp hx with rfl|hh
    · simp [f]
    exact ite_eq_right (mem_sdiff.mp hh).2
  intro x hx y hy ne
  by_cases e : x ∈ D
  · by_cases l : y ∈ D
    · exact (ne (by simp [f,e,l])).elim
    simpa only [f,ite_eq_left e,ite_eq_right l] using (hm x e a ha y hy l).1
  by_cases l : y ∈ D
  · simpa only [f,ite_eq_left l,ite_eq_right e] using (hm y l a ha x hx e).2
  simp [f,e,l]

omit [Fintype V] in
theorem prime_collapse (r : V → V → Prop) (ht : 2 ≤ T.card) :
    ∃ S, 2 ≤ S.card ∧ PrimeSet r S ∧ ∃ g, Collapse r T S g := by
  classical
  let C := T.powerset.filter fun S => 2 ≤ S.card ∧ ∃ g, Collapse r T S g
  have self : Collapse r T T id :=
    ⟨Subset.refl _,fun _ hx => hx,fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image C Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht,id,self⟩⟩
  obtain ⟨_,hc,g,hg⟩ := mem_filter.mp hs
  refine ⟨S,hc,?_,g,hg⟩
  intro D sub hd hm
  by_contra hn
  obtain ⟨U,hu,lt,f,hf⟩ := contract sub hd hm hn
  exact (not_lt.mpr (hmin U (mem_filter.mpr
    ⟨mem_powerset.mpr (hf.sub.trans hg.sub),hu,f ∘ g,hg.compose hf⟩))) lt

end
end Triangle
