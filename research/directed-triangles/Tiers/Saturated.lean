import Tiers.Core

/-! Every nonadjacent target is reachable in two steps using a
residual middle vertex. With equal indegrees this places each internal
arc on a four-cycle entirely within the residual set. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {T : Finset V}
  {a z x y : V}

theorem Residual.reaches (h : Residual r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hm : ∀ v ∈ T, margin r v = 0) (ha : a ∈ T) (hz : z ∈ neutral r a) :
    ∃ u ∈ T, r a u ∧ r u z := by
  classical
  by_contra hn
  let b (v : V) : ℕ := if v ∈ T ∧ r v z then 1 else 0
  let H (v : V) : ℕ := if v ≠ a ∧ (r v z ∨ z ∈ neutral r v) then 1 else 0
  have hp (v : V) (hv : 0 < b v) : r v z := by
    by_contra he
    simp [b,he] at hv
  have hb (v : V) : b v ≤ H v := by
    by_cases he : r v z
    · have hne : v ≠ a := by rintro rfl; exact (mem_neutral.mp hz).2.1 he
      simp [b,H,he,hne]
      split <;> decide
    simp [b,he]
  have hc (v u : V) (e : r v u) : b u ≤ H v := by
    by_cases he : u ∈ T ∧ r u z
    · have hne : v ≠ a := by rintro rfl; exact hn ⟨u,he.1,e,he.2⟩
      have hcost : H v = 1 := ite_eq_left ⟨hne,two_steps hr ht e he.2⟩
      rw [hcost, show b u = 1 from ite_eq_left he]
    simp [b,he]
  have hh := (target r z b H hp hb hc).add
    (ordinary hr ht ((fun _ => 1) + atom z (-1)) (fun v => by
      simp only [Pi.add_apply,atom]
      split <;> decide))
  simp only [score_add,score_atom,constant_score] at hh
  have hnn (v : V) (hv : v ∈ T) :
      0 ≤ 2 * (b v : ℤ) - H v + (margin r v * 1 + -1 * entry r v z) := by
    rw [hm v hv]
    by_cases he : r v z
    · rw [entry_one.mpr he]
      simp only [b,hv,he,and_self,ite_true]
      unfold H
      split <;> decide
    by_cases hn' : z ∈ neutral r v
    · rw [entry_minus.mpr hn']
      simp only [b,he,and_false,ite_false]
      unfold H
      split <;> decide
    simp [b,H,he,hn',entry,mark,blank,-mem_neutral]
  have he := h.equal _ hh hnn a ha
  rw [hm a ha,entry_minus.mpr hz] at he
  simp [b,H,(mem_neutral.mp hz).2.1] at he

def Squares (r : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, r x y → ∃ u ∈ T, ∃ v ∈ T, r y u ∧ r u v ∧ r v x

theorem Residual.squares (h : Residual r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hm : ∀ v ∈ T, margin r v = 0) (hs : T ⊆ critical r d) : Squares r T := by
  intro x hx y hy hxy
  have hn : ¬incoming r x ⊆ incoming r y := by
    intro hsub
    have he := eq_of_subset_of_card_le hsub (by
      have := (mem_critical.mp (hs hx)).2
      have := (mem_critical.mp (hs hy)).2
      omega)
    exact hr.loopless x (mem_incoming.mp (he.symm ▸ (mem_incoming.mpr hxy)))
  obtain ⟨p,hpx,hpy⟩ := not_subset.mp hn
  have hpx' := mem_incoming.mp hpx
  have hp := (two_steps hr ht hpx' hxy).resolve_left (mt mem_incoming.mpr hpy)
  have hn' := mem_neutral.mp hp
  obtain ⟨u,hu,hyu,hup⟩ := h.reaches hr ht hm hy
    (mem_neutral.mpr ⟨hn'.1.symm,hn'.2.2,hn'.2.1⟩)
  have hun := (two_steps hr ht hup hpx').resolve_left (fun hux => ht ⟨x,y,u,hxy,hyu,hux⟩)
  obtain ⟨v,hv,huv,hvx⟩ := h.reaches hr ht hm hu hun
  exact ⟨u,hu,v,hv,hyu,huv,hvx⟩

end
end Triangle
