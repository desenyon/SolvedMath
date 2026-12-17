import Tiers.Five
import Tiers.Seven

/-! Necessary conditions for a triangle-free graph on at most 3d vertices
with minimum outdegree d and minimum indegree at least d−1. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}
  {T U : Finset V}

-- Two columns covering the rows of T cannot contain any diagonal on T.
theorem Residual.uncovered (h : Residual r T) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (z : V) {u : V} (hu : u ∈ T) :
    ∃ v ∈ T, ¬r v z ∧ ¬r v u := by
  classical
  by_contra! hn
  have ha := ordinary hr ht (atom z 1 + atom u 1) (fun v => by
    simp only [Pi.add_apply,atom]
    split <;> split <;> decide)
  have hnn (v : V) (hv : v ∈ T) : 0 ≤ score r v (atom z 1 + atom u 1) := by
    rw [score_add,score_atom,score_atom]
    have := entry_limits r v u
    have := entry_limits r v z
    by_cases he : r v z
    · rw [entry_one.mpr he]
      omega
    rw [entry_one.mpr (hn v hv he)]
    omega
  have he := h.equal _ ha hnn u hu
  have huz : r u z := by
    by_contra hneg
    exact different hr (hn u hu hneg) rfl
  rw [score_add,score_atom,score_atom,entry_diag hr,entry_one.mpr huz] at he
  omega

theorem Residual.two_misses (h : Residual r T) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (hsize : 1 < T.card) (z e : V) :
    ∃ v ∈ T, v ≠ e ∧ ¬r v z := by
  classical
  by_contra! hn
  let D := T.erase e
  have hd : D.Nonempty := by
    apply card_pos.mp
    unfold D
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨v,hv,hvd,u,hu,hvu⟩ := h.enters hd (erase_subset _ _)
    (fun a ha => hn a (mem_erase.mp ha).2 (mem_erase.mp ha).1)
  have hve : v = e := by
    by_contra he
    exact hvd (mem_erase.mpr ⟨he,hv⟩)
  obtain ⟨w,hw,hwz,hwu⟩ := h.uncovered hr ht z (mem_erase.mp hu).2
  have hwe : w = e := by
    by_contra he
    exact hwz (hn w hw he)
  exact hwu ((hve.trans hwe.symm) ▸ hvu)

/-- Delete groups sharing a target whenever every predecessor still present
of every vertex in the group itself belongs to the group. -/
inductive Remaining (r : V → V → Prop) (d : ℕ) [DecidableEq V] : Finset V → Prop
  | start : Remaining r d (critical r d)
  | remove {U D : Finset V} {z : V} : Remaining r d U → D ⊆ U →
      (∀ v ∈ D, r v z) → (∀ v ∈ U, ∀ u ∈ D, r v u → v ∈ D) →
      Remaining r d (U \ D)

theorem Remaining.retains [DecidableEq V] (rem : Remaining r d U)
    (h : Residual r T) (hs : T ⊆ critical r d) : T ⊆ U := by
  induction rem with
  | start => exact hs
  | remove _ _ hz hp ih =>
    exact fun v hv => mem_sdiff.mpr
      ⟨ih hv,h.outside hz (fun a ha => hp a (ih ha)) v hv⟩

structure Restrictions (r : V → V → Prop) (U : Finset V) : Prop where
  size : 7 ≤ U.card
  triple : HasShortcut r U
  cover : ∀ v, ∃ u ∈ U, r u v
  core : ∃ T ⊆ U, 7 ≤ T.card ∧ HasShortcut r T ∧ Squares r T ∧
    ∀ v ∈ T, ∀ z ∈ neutral r v, ∃ u ∈ T, r v u ∧ r u z
  misses : ∀ z e, ∃ v ∈ U, v ≠ e ∧ ¬r v z

variable [Nonempty V] (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 1)
include hr hn ho hi

theorem seven_remaining [DecidableEq V] (ht : ¬HasTriangle r) (rem : Remaining r d U) :
    Fintype.card V = 3*d ∧ Restrictions r U := by
  obtain ⟨he,T,hT,hsub,S,hs,q,h⟩ := residual_core hr ht hn ho hi
  have hin := rem.retains hT hsub
  have hsu := hs.trans hin
  have hm := hT.tight hr ht (fun v => by
    have := margin_bounds hr hn (ho v)
    have := hi v
    omega)
  have sq := hT.squares hr ht hm hsub
  have tr : HasShortcut r T := by
    obtain ⟨a,ha,b,hb,c,hc,htr⟩ := h.triple
    exact ⟨a,hs ha,b,hs hb,c,hs hc,htr⟩
  have h7 := seven_of_squares hr ht sq tr
  refine ⟨he,h7.trans (card_le_card hin),?_,?_,⟨T,hin,h7,tr,sq,?_⟩,?_⟩
  · obtain ⟨a,ha,b,hb,c,hc,htr⟩ := h.triple
    exact ⟨a,hsu ha,b,hsu hb,c,hsu hc,htr⟩
  · intro v
    obtain ⟨u,hu,hev⟩ := h.cover v
    exact ⟨u,hsu hu,hev⟩
  · exact fun _ hv _ hz => hT.reaches hr ht hm hv hz
  intro z e
  obtain ⟨v,hv,hve,hvz⟩ := hT.two_misses hr ht (by omega) z e
  exact ⟨v,hin hv,hve,hvz⟩

theorem seven_critical (ht : ¬HasTriangle r) :
    Fintype.card V = 3*d ∧ Restrictions r (critical r d) := by
  classical
  exact seven_remaining hr hn ho hi ht .start

theorem triangle_of_six_exceptions (hl : (Low r d).card ≤ 6) : HasTriangle r := by
  by_contra ht
  have hsub : critical r d ⊆ Low r d := by
    intro v hv
    have := (mem_critical.mp hv).2
    exact mem_low.mpr (by omega)
  have := (seven_critical hr hn ho hi ht).2.size.trans (card_le_card hsub)
  omega

theorem triangle_of_no_shortcut (hl : ¬HasShortcut r (critical r d)) : HasTriangle r := by
  by_contra ht
  exact hl (seven_critical hr hn ho hi ht).2.triple

end
end Triangle
