import Decrease

/-! Choose a positive integer assignment of minimum total mass on a
fixed support. No coordinate can exceed twice its successor mass. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} {r : V → V → Prop} {T : Finset V} {p : V → ℤ}

theorem Expansion.minimum (h : Expansion r T p) (ht : T.Nonempty)
    (ho : ∀ x ∈ T, ∃ y ∈ T, r x y) :
    ∃ q, Expansion r T q ∧ ∀ x ∈ T, q x ≤ 2 * ∑ y ∈ rightRows r T x, q y := by
  classical
  let P := fun n : ℕ => ∃ q, Expansion r T q ∧ (∑ v ∈ T, q v).toNat = n
  have he : ∃ n, P n := ⟨_,p,h,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec he
  have hp : 0 < ∑ v ∈ T, q v := sum_pos hq.pos ht
  refine ⟨q,hq,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := ho x hx
  have hs := sum_pos (f := q) (fun _ k => hq.pos _ (mem_right.mp k).1)
    (show (rightRows r T x).Nonempty from ⟨y,mem_right.mpr ⟨hy,e⟩⟩)
  by_contra! hn
  have m := Nat.find_min' he (show P ((∑ v ∈ T, (q v - if v = x then 1 else 0))).toNat
    from ⟨_,hq.decrease (by omega : 1 < q x) hn,rfl⟩)
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left hx] at m
  omega

theorem capped_expansion [Fintype V] [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ v, 0 < (firstNeighbors r v).card) :
    ∃ T : Finset V, T.Nonempty ∧ ∃ q, Expansion r T q ∧
      (∀ x ∈ T, q x ≤ 2 * ∑ y ∈ rightRows r T x, q y) ∧
      ∀ x ∈ T, 7*q x ≤ 2 * ∑ y ∈ T, q y := by
  obtain ⟨T,hn,hout,p,hp⟩ := internal_expansion hr (fun v => by
    obtain ⟨z,hz⟩ := card_pos.mp (ho v)
    exact ⟨z,mem_firstNeighbors.mp hz⟩)
  obtain ⟨q,hq,cap⟩ := hp.minimum hn hout
  refine ⟨T,hn,q,hq,cap,?_⟩
  intro x hx
  obtain ⟨y,_,e⟩ := hout x hx
  have := hq.budget hr ht hx e
  have := cap x hx
  omega

end
end Triangle
