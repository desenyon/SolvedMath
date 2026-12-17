import Triangle

/-! Exact accounting when deleting one vertex from an oriented graph. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {x : V}

def RegularAt (r : V → V → Prop) (d : ℕ) (u : V) : Prop :=
  (firstNeighbors r u).card = d ∧ (incoming r u).card = d

/-- Only vertices distinct from x have a prescribed semidegree. -/
def Outside (r : V → V → Prop) (d : ℕ) (x : V) : Prop :=
  ∀ v, v ≠ x → d ≤ (firstNeighbors r v).card ∧ d ≤ (incoming r v).card

def without (r : V → V → Prop) (x : V) (u v : {t // t ≠ x}) : Prop := r u v

omit [Fintype V] in
theorem reverse_oriented (hr : IsOriented r) : IsOriented (fun u v => r v u) :=
  IsOriented.of_asymmetric fun h => hr.asymmetric h

omit [Fintype V] in
theorem reverse_free (ht : ¬HasTriangle r) : ¬HasTriangle (fun u v => r v u) := by
  rintro ⟨a,b,c,hab,hbc,hca⟩
  exact ht ⟨c,b,a,hbc,hab,hca⟩

theorem Outside.reverse (h : Outside r d x) : Outside (fun u v => r v u) d x :=
  fun v hv => (h v hv).symm

omit [Fintype V] in
theorem without_oriented (hr : IsOriented r) (x : V) : IsOriented (without r x) :=
  IsOriented.of_asymmetric fun h => hr.asymmetric h

omit [Fintype V] in
theorem without_free (ht : ¬HasTriangle r) (x : V) : ¬HasTriangle (without r x) := by
  rintro ⟨a,b,c,hab,hbc,hca⟩
  exact ht ⟨a,b,c,hab,hbc,hca⟩

variable [DecidableEq V]

theorem without_order (x : V) : Fintype.card {t // t ≠ x} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype]
  have h : univ.filter (fun t => t ≠ x) = univ.erase x := by ext; simp
  rw [h,card_erase_add_one (mem_univ _),card_univ]

open scoped Classical in
theorem without_out (r : V → V → Prop) (x : V) (u : {t // t ≠ x}) :
    (firstNeighbors (without r x) u).card + (if r u x then 1 else 0) =
      (firstNeighbors r u).card := by
  classical
  have h : firstNeighbors (without r x) u =
      (firstNeighbors r u).subtype (fun t => t ≠ x) := by
    ext v
    simp [without]
  have he : (firstNeighbors r u).filter (fun t => t ≠ x) =
      (firstNeighbors r u).erase x := by ext; simp [and_comm]
  rw [h,card_subtype,he]
  split
  · next hx => exact card_erase_add_one (mem_firstNeighbors.mpr hx)
  · next hx => simp [hx]

theorem without_degrees (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (hd : Outside r d x) (u : {t // t ≠ x}) :
    d ≤ (firstNeighbors (without r x) u).card + 1 ∧
    d ≤ (incoming (without r x) u).card + 1 ∧
    (neutral (without r x) u).card ≤ (firstNeighbors (without r x) u).card ∧
    (Tight (without r x) u → Fintype.card V = 3*d ∧ r u x ∧ RegularAt r d u ∧
      (firstNeighbors (without r x) u).card + 1 = d) := by
  classical
  have h₀ := without_order x
  have h₁ := without_out r x u
  have h₂ := without_out (fun a b => r b a) x u
  change (incoming (without r x) u).card + (if r x u then 1 else 0) =
    (incoming r u).card at h₂
  have h₃ := partition (without_oriented hr x) u
  have h₄ := hd u u.property
  unfold Tight RegularAt
  by_cases hu : r u x
  · simp only [hu,hr.asymmetric hu,ite_true,ite_false] at h₁ h₂
    exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega,hu,⟨by omega,by omega⟩,by omega⟩⟩
  simp only [hu,ite_false] at h₁
  split at h₂ <;> exact ⟨by omega,by omega,by omega,fun h => by omega⟩

end
end Triangle
