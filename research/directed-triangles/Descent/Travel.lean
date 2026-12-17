import Descent.Wheel

/-! A quantity nondecreasing on the first step into each
out-neighborhood is nondecreasing on every arc. Four-cycles and
two-step reachability then make the quantity constant. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Wheel
noncomputable section
variable {V : Type*} [Fintype V] {T : Finset V} {r : V → V → Prop}
  {x y : V} (h : Wheel r T)
include h

theorem advance {A : Type*} [Preorder A] (f : V → A)
    (step : ∀ x ∈ T, ∀ y, First r (rightRows r T x) y → f x ≤ f y)
    (hx : x ∈ T) (hy : y ∈ T) (e : r x y) : f x ≤ f y := by
  classical
  let B (a : V) := rightRows r T a ∩ leftRows r T y
  by_contra hn
  let bad := T.filter fun a => r a y ∧ ¬f a ≤ f y
  obtain ⟨a,ha,hmin⟩ := exists_min_image bad (fun a => (B a).card)
    ⟨x,mem_filter.mpr ⟨hx,e,hn⟩⟩
  obtain ⟨ha,eay,hnay⟩ := mem_filter.mp ha
  have hy' : y ∈ rightRows r T a := mem_right.mpr ⟨hy,eay⟩
  obtain ⟨b,hb⟩ := (h.after a ha).source h.hr h.ht ⟨y,hy'⟩
  have hab := step a ha b hb
  have hne : y ≠ b := by rintro rfl;exact hnay hab
  have eby := hb.2 y hy' hne
  obtain ⟨hbt,eab⟩ := mem_right.mp hb.1
  have hbad : b ∈ bad := mem_filter.mpr ⟨hbt,eby,fun k => hnay (hab.trans k)⟩
  have hs : B b ⊆ B a := by
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
    obtain ⟨hut,ebu⟩ := mem_right.mp hu₁
    have har := h.before y hy a (mem_left.mpr ⟨ha,eay⟩) u hu₂ (apart h.hr eab ebu)
    exact mem_inter.mpr ⟨mem_right.mpr ⟨hut,har.resolve_right
      (fun eua => h.ht ⟨a,b,u,eab,ebu,eua⟩)⟩,hu₂⟩
  have he := eq_of_subset_of_card_le hs (hmin b hbad)
  have hm : b ∈ B a := mem_inter.mpr ⟨hb.1,mem_left.mpr ⟨hbt,eby⟩⟩
  rw [← he] at hm
  exact h.hr.loopless b (mem_right.mp (mem_inter.mp hm).1).2

theorem constant {A : Type*} [PartialOrder A] (f : V → A)
    (step : ∀ x ∈ T, ∀ y, First r (rightRows r T x) y → f x ≤ f y)
    (hx : x ∈ T) (hy : y ∈ T) : f x = f y := by
  have le (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ T) : f a ≤ f b := by
    by_cases he : a = b
    · exact he ▸ le_rfl
    rcases h.link ha hb he with e|e|⟨u,hu,e,g⟩
    · exact h.advance f step ha hb e
    · obtain ⟨u,hu,v,hv,e₁,e₂,e₃⟩ := h.sq b hb a ha e
      exact (h.advance f step ha hu e₁).trans ((h.advance f step hu hv e₂).trans (h.advance f step hv hb e₃))
    exact (h.advance f step ha hu e).trans (h.advance f step hu hb g)
  exact le_antisymm (le x hx y hy) (le y hy x hx)

theorem out_eq (hx : x ∈ T) (hy : y ∈ T) :
    (rightRows r T x).card = (rightRows r T y).card := by
  classical
  refine h.constant (fun i => (rightRows r T i).card) ?_ hx hy
  intro i hi j hj
  obtain ⟨hj',eij⟩ := mem_right.mp hj.1
  obtain ⟨u,hu,eju,niu⟩ := h.escape hi hj' eij
  have hs : insert u ((rightRows r T i).erase j) ⊆ rightRows r T j := by
    apply insert_subset (mem_right.mpr ⟨hu,eju⟩)
    intro v hv
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    exact mem_right.mpr ⟨(mem_right.mp hm).1,hj.2 v hm hne⟩
  have hc := card_le_card hs
  rw [card_insert_of_notMem (fun hn => niu (mem_right.mp (mem_erase.mp hn).2).2),
    card_erase_add_one hj.1] at hc
  exact hc

end
end Triangle.Wheel
