import Adjacent.Comparison

/-! Work in a partially saturated extension. Only arcs from common
predecessors to the distinguished successor may be added. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S : Finset V} {q : V → ℤ}
  {x y z u v : V}

open scoped Classical in
def leftRows (r : V → V → Prop) (S : Finset V) (x : V) := S.filter (fun u => r u x)

open scoped Classical in
def rightRows (r : V → V → Prop) (S : Finset V) (y : V) := S.filter (fun u => r y u)

omit [Fintype V] in
@[simp] theorem mem_left : u ∈ leftRows r S x ↔ u ∈ S ∧ r u x := by
  classical
  simp [leftRows]

omit [Fintype V] in
@[simp] theorem mem_right : u ∈ rightRows r S y ↔ u ∈ S ∧ r y u := by
  classical
  simp [rightRows]

theorem entry_diag (hr : IsOriented r) (v : V) : entry r v v = 0 := by
  simp [entry,mark,blank,hr.loopless]

theorem entry_rev (hr : IsOriented r) (he : r v u) : entry r u v = 0 := by
  simp [entry,mark,blank,he,hr.asymmetric he]

theorem entry_le_zero (he : ¬r u v) : entry r u v ≤ 0 := by
  have := entry_limits r u v
  have : entry r u v ≠ 1 := fun h => he (entry_one.mp h)
  omega

theorem entry_zero (hne : u ≠ v) (h : entry r u v = 0) : r v u := by
  by_contra hn
  have h' : ¬ r u v := fun he => by rw [entry_one.mpr he] at h;omega
  have he := entry_minus.mpr (mem_neutral.mpr ⟨hne.symm,h',hn⟩)
  omega

structure PairSupport (r : V → V → Prop) (x y z : V) (S : Finset V) (q : V → ℤ) : Prop where
  hr : IsOriented r
  ht : ¬HasTriangle r
  xy : r x y
  xz : r x z
  yz : r y z
  weights : Charges r S q
  cover : ∀ a, ∃ u ∈ S, r u a
  split : ∀ u ∈ S, u ≠ x → u ≠ y → entry r u z = -1
  noBoth : ∀ u ∈ S, r u x → ¬r u y

theorem support_extension (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hc : Irreducible r) (ho : ∀ u, 0 < (firstNeighbors r u).card)
    (hxy : r x y) (hxz : r x z) (hyz : r y z)
    (hin : ∀ u, (neutral r u).card ≤ (firstNeighbors r u).card + 1)
    (hout : ∀ u, u ≠ x → u ≠ y → (neutral r u).card < (firstNeighbors r u).card) :
    ∃ s S q, (∀ a b, r a b → s a b) ∧
      (∀ u ∈ S, ∀ b, s u b ↔ r u b) ∧
      (∀ u ∈ S, ∀ b, s b u ↔ r b u) ∧ PairSupport s x y z S q := by
  classical
  let : Nonempty V := ⟨x⟩
  let K : Finset V := {x,y}
  have hz : Receives r K z := by
    simp [Receives,K,hxz,hyz]
  let s := ExtendAt r K z
  obtain ⟨hs,hts,hfill⟩ := extend_graph hr ht (show K.Nonempty from ⟨x,by simp [K]⟩) hz
  have hzs : Receives s K z := fun u hu => .inl (hz u hu)
  have hn (u : V) : (neutral s u).card ≤ (neutral r u).card := by
    apply card_le_card
    intro a ha
    obtain ⟨hne,h₁,h₂⟩ := mem_neutral.mp ha
    exact mem_neutral.mpr ⟨hne,fun h => h₁ (.inl h),fun h => h₂ (.inl h)⟩
  have hd := extend_out r K z
  obtain ⟨T,hT,hsp⟩ := split_support hs hts hzs
    (fun u _ => (hn u).trans ((hin u).trans (Nat.add_le_add_right (hd u) 1)))
    (fun u hu => Or.inl (lt_of_le_of_lt (hn u) (lt_of_lt_of_le
      (hout u (fun e => hu (by simp [K,e])) (fun e => hu (by simp [K,e]))) (hd u))))
  obtain ⟨U,hU,w,hw⟩ := charged_rows hT
  have hnot (a : V) (ha : a ∈ U) : ¬Feeds s K a := by
    by_cases he : a ∈ K
    · exact fun h => hs.loopless a (h a he)
    exact hT.misses hs hts hfill hzs hsp (hU ha) he
  have hzU : z ∉ U := by
    intro hz'
    have hbad := hsp z (hU hz') (hz.outside hr)
    rw [entry_diag hs] at hbad
    omega
  refine ⟨s,U,w,fun _ _ h => .inl h,?_,?_,hs,hts,.inl hxy,.inl hxz,.inl hyz,hw,
    hw.balanced.cover hs hts (extend_connected hc K z)
      (fun u => lt_of_lt_of_le (ho u) (hd u)),?_,?_⟩
  · exact fun a ha b => ⟨fun h => h.resolve_right fun h' =>
      hnot a ha fun u hu => .inl (h'.2.1 u hu),fun h => .inl h⟩
  · exact fun a ha b => ⟨fun h => h.resolve_right fun h' =>
      hzU (h'.1 ▸ ha),fun h => .inl h⟩
  · exact fun a ha hne hne' => hsp a (hU ha) (by simp [K,hne,hne'])
  exact fun a ha hx hy => hnot a ha (by simp [Feeds,K,hx,hy])

namespace PairSupport
variable (h : PairSupport r x y z S q)
include h

theorem left_nonempty : (leftRows r S x).Nonempty := by
  obtain ⟨a,ha,he⟩ := h.cover x
  exact ⟨a,mem_left.mpr ⟨ha,he⟩⟩

theorem left_entries (hu : u ∈ leftRows r S x) :
    entry r u x = 1 ∧ entry r u y = -1 ∧ entry r u z = -1 ∧ entry r y u = -1 := by
  obtain ⟨hs,he⟩ := mem_left.mp hu
  have hx := different h.hr he
  have hy := apart h.hr he h.xy
  have h₁ := h.noBoth u hs he
  have h₂ : ¬r y u := fun h' => h.ht ⟨u,x,y,he,h.xy,h'⟩
  exact ⟨entry_one.mpr he,entry_minus.mpr (mem_neutral.mpr ⟨hy.symm,h₁,h₂⟩),
    h.split u hs hx hy,entry_minus.mpr (mem_neutral.mpr ⟨hy,h₂,h₁⟩)⟩

theorem not_isolated (hu : u ∈ S) (hx : u ≠ x) (hy : u ≠ y)
    (h₁ : ¬r u x) (h₂ : ¬r u y) (h₃ : ¬r y u) : r x u := by
  by_contra h₄
  let b := atom u (-1) + atom z (-1)
  have hn (v : V) (hv : v ∈ S) : 0 ≤ score r v b := by
    unfold b
    rw [score_add,score_atom,score_atom]
    by_cases hvx : v = x
    · subst v
      rw [entry_minus.mpr (mem_neutral.mpr ⟨hx,h₄,h₁⟩),entry_one.mpr h.xz]
      decide
    by_cases hvy : v = y
    · subst v
      rw [entry_minus.mpr (mem_neutral.mpr ⟨hy,h₃,h₂⟩),entry_one.mpr h.yz]
      decide
    rw [h.split v hv hvx hvy]
    have := entry_limits r v u
    omega
  have hh := h.weights.balanced.equal b hn u hu
  unfold b at hh
  rw [score_add,score_atom,score_atom,entry_diag h.hr,h.split u hu hx hy] at hh
  omega

end PairSupport
end
end Triangle
