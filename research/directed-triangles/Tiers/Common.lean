import Tiers.Tests
import Adjacent.Setup

/-! An adjacent pair of rows may have deficit one each. Arbitrarily
many other rows can tie as long as they have the same target. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {x y z v : V} {d : ℕ}

def margin (r : V → V → Prop) (v : V) : ℤ :=
  (firstNeighbors r v).card - ((neutral r v).card : ℤ)

theorem constant_score (r : V → V → Prop) (v : V) (a : ℤ) :
    score r v (fun _ => a) = margin r v * a := by simp [score,margin,sub_mul]

theorem margin_bounds (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (ho : d ≤ (firstNeighbors r v).card) :
    ((incoming r v).card : ℤ) + 1 - d ≤ margin r v := by
  have := partition hr v
  unfold margin
  omega

theorem common_pair (hr : IsOriented r) (hxy : r x y) (hxz : r x z) (hyz : r y z)
    (hx : -1 ≤ margin r x) (hy : -1 ≤ margin r y)
    (ho : ∀ u, u ≠ x → u ≠ y → 0 ≤ margin r u)
    (hz : ∀ u, u ≠ x → u ≠ y → margin r u = 0 → r u z) :
    HasTriangle r := by
  classical
  by_contra ht
  let : Nonempty V := ⟨x⟩
  let w : V → ℤ := (fun _ => 100) + atom x 6 + atom y 8
  have hw (u : V) : 0 ≤ w u := by
    simp only [w,Pi.add_apply,atom]
    split <;> split <;> decide
  let b : V → ℕ := fun u => if u = y then 101 else if u = x then 97
    else if margin r u = 0 then 60 else 0
  let H : V → ℕ := fun u => if u = y ∨ r u y then 101
    else if u = x ∨ r u x then 97 else 60
  have hp (u : V) (h : 0 < b u) : r u z := by
    unfold b at h
    split at h
    · subst u;exact hyz
    split at h
    · subst u;exact hxz
    split at h
    · exact hz u (by assumption) (by assumption) (by assumption)
    omega
  have hcmp (a u : V) (he : a = u ∨ r a u) : b u ≤ H a := by
    by_cases hu : u = y
    · subst u; simp [b,H,he]
    by_cases hu' : u = x
    · subst u; simp only [b,H,ite_eq_right hu,ite_eq_left he]
      split_ifs <;> decide
    simp only [b,H,ite_eq_right hu,ite_eq_right hu']
    split_ifs <;> decide
  have htier := target r z b H hp (fun u => hcmp u u (.inl rfl))
    (fun u v e => hcmp u v (.inr e))
  obtain ⟨u,hu⟩ := ((ordinary hr ht w hw).add htier).witness hr
  unfold w at hu
  rw [score_add,score_add,score_atom,score_atom,constant_score] at hu
  by_cases hux : u = x
  · subst u
    rw [entry_diag hr,entry_one.mpr hxy] at hu
    simp [b,H,different hr hxy,hxy] at hu
    omega
  by_cases huy : u = y
  · subst u
    rw [entry_rev hr hxy,entry_diag hr] at hu
    simp [b,H] at hu
    omega
  have := ho u hux huy
  have := entry_limits r u x
  have := entry_limits r u y
  simp only [b,H,hux,huy,ite_false,false_or] at hu
  by_cases he : r u y
  · rw [entry_one.mpr he,ite_eq_left he] at hu
    split at hu <;> omega
  rw [ite_eq_right he] at hu
  by_cases he' : r u x
  · rw [entry_one.mpr he',ite_eq_left he'] at hu
    split at hu <;> omega
  rw [ite_eq_right he'] at hu
  split at hu <;> omega

theorem triangle_shared_pair (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : r x y) (hxz : r x z) (hyz : r y z)
    (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card + 1)
    (hz : ∀ u, u ≠ x → u ≠ y → (firstNeighbors r u).card = d →
      (incoming r u).card + 1 = d → r u z) : HasTriangle r := by
  have hlow (v : V) : -1 ≤ margin r v := by
    have := margin_bounds hr hn (ho v)
    have := hi v
    omega
  refine common_pair hr hxy hxz hyz (hlow x) (hlow y) ?_ ?_
  · intro u hux huy
    have := margin_bounds hr hn (ho u)
    have := hl u hux huy
    omega
  intro u hux huy hm
  have := partition hr u
  have := ho u
  have := hl u hux huy
  unfold margin at hm
  exact hz u hux huy (by omega) (by omega)

end
end Triangle
