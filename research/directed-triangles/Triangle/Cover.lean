import Triangle.Weighted

/-! Minimize the union of out-neighborhoods needed to witness all weight tests.
At a minimum these neighborhoods cannot send edges out of their union. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

def Tight (r : V → V → Prop) (v : V) : Prop :=
  (neutral r v).card = (firstNeighbors r v).card

def Supports (r : V → V → Prop) (X : Finset V) : Prop :=
  ∀ w : V → ℕ, ∃ v, firstNeighbors r v ⊆ X ∧
    (∑ x ∈ firstNeighbors r v, w x) ≤ ∑ x ∈ neutral r v, w x

def ClosedOut (r : V → V → Prop) (X : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → r x y → y ∈ X

variable [DecidableEq V]

omit [Fintype V] in
theorem sum_bonus (s X : Finset V) (w : V → ℕ) (m : ℕ) :
    (∑ x ∈ s, (w x + if x ∈ X then m else 0)) =
      (∑ x ∈ s, w x) + (s ∩ X).card * m := by
  have hf : s.filter (fun x => x ∈ X) = s ∩ X := by ext; simp
  rw [sum_add_distrib, ← sum_filter, hf, sum_const, smul_eq_mul]

/-- The bonus dominates all lower-order weights together. -/
private theorem separate {a b c e m : ℕ} (h : a + c*m ≤ b + e*m) (hb : b < m)
    (he : e ≤ c) : e = c ∧ a ≤ b := by
  have heq : e = c := by
    by_contra hn
    have hle := Nat.mul_le_mul_right m (show e+1 ≤ c by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  subst e
  exact ⟨rfl, Nat.le_of_add_le_add_right h⟩

omit [DecidableEq V] in
theorem supports_univ [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r) :
    Supports r univ := by
  intro w
  by_cases h : ∃ x, 0 < w x
  · obtain ⟨v, _, hv⟩ := weighted hr ht w h
    exact ⟨v, subset_univ _, hv⟩
  have hw : ∀ x, w x = 0 := fun x => Nat.eq_zero_of_not_pos fun hx => h ⟨x, hx⟩
  exact ⟨Classical.arbitrary V, subset_univ _, by simp [hw]⟩

theorem refine_support (hb : ∀ v, (neutral r v).card ≤ (firstNeighbors r v).card)
    {X : Finset V} (hX : Supports r X) (w : V → ℕ) :
    ∃ v, firstNeighbors r v ⊆ X ∧ neutral r v ⊆ X ∧ Tight r v ∧
      (∑ x ∈ firstNeighbors r v, w x) ≤ ∑ x ∈ neutral r v, w x := by
  let m := (∑ x, w x) + 1
  obtain ⟨v, hv, hw⟩ := hX (fun x => w x + if x ∈ X then m else 0)
  rw [sum_bonus, sum_bonus, inter_eq_left.mpr hv] at hw
  have hz : (∑ x ∈ neutral r v, w x) < m :=
    Nat.lt_succ_of_le (sum_le_sum_of_subset (subset_univ _))
  have hl : (neutral r v ∩ X).card ≤ (neutral r v).card := card_le_card inter_subset_left
  obtain ⟨he, hw'⟩ := separate hw hz (hl.trans (hb v))
  have h₁ := hb v
  have h₂ : neutral r v ∩ X = neutral r v :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ⟨v, hv, inter_eq_left.mp h₂, le_antisymm h₁ (he.symm.le.trans hl), hw'⟩

omit [DecidableEq V] in
/-- Every nonempty triangle-free oriented graph with no excess of non-neighbors
has a set closed under outgoing edges, covered by out-neighbors of tight vertices.
If the graph has no sink, this set is nonempty. -/
theorem closed_cover [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hb : ∀ v, (neutral r v).card ≤ (firstNeighbors r v).card) :
    ∃ X, Supports r X ∧ ClosedOut r X ∧ ∀ x ∈ X, ∃ v, Tight r v ∧ r v x := by
  classical
  let candidates := (univ : Finset (Finset V)).filter (Supports r)
  have h : (univ : Finset V) ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _, supports_univ hr ht⟩
  obtain ⟨X, hm, hmin⟩ := exists_min_image candidates Finset.card ⟨_, h⟩
  have hX : Supports r X := (mem_filter.mp hm).2
  let T := univ.filter fun v => firstNeighbors r v ⊆ X ∧ neutral r v ⊆ X ∧ Tight r v
  let Y := OAI.SeymourSecondNeighborhood.image r T
  have hy : Supports r Y := by
    intro w
    obtain ⟨v, ho, hz, htight, hw⟩ := refine_support hb hX w
    have hv : v ∈ T := mem_filter.mpr ⟨mem_univ _, ho, hz, htight⟩
    exact ⟨v, firstNeighbors_subset_image hv, hw⟩
  have hyx : Y ⊆ X := by
    intro x hx
    obtain ⟨v, hv, hvx⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hx
    exact (mem_filter.mp hv).2.1 (mem_firstNeighbors.mpr hvx)
  have he : Y = X := eq_of_subset_of_card_le hyx
    (hmin Y (mem_filter.mpr ⟨mem_univ _, hy⟩))
  refine ⟨X, hX, ?_, ?_⟩
  · intro x y hx hxy
    rw [← he] at hx
    obtain ⟨v, hv, hvx⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hx
    obtain ⟨ho, hz, _⟩ := (mem_filter.mp hv).2
    by_cases hvy : r v y
    · exact ho (mem_firstNeighbors.mpr hvy)
    apply hz
    apply mem_neutral.mpr
    exact ⟨fun h => hr.asymmetric hvx (h ▸ hxy), hvy, fun h => ht ⟨v, x, y, hvx, hxy, h⟩⟩
  · intro x hx
    rw [← he] at hx
    obtain ⟨v, hv, hvx⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hx
    exact ⟨v, (mem_filter.mp hv).2.2.2, hvx⟩

end
end Triangle
