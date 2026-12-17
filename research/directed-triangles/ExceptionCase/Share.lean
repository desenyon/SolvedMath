import ExceptionCase.Erase

/-! Cover the graph after deleting the exception, then lift the witnesses. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {x : V}

/-- The complement of a set closed under successors is closed under predecessors.
With both minimum degrees at least d-1, two such nonempty parts need 4d-2 vertices. -/
theorem full_closed (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (hn : Fintype.card V + 1 ≤ 3*d)
    (ho : ∀ u, d ≤ (firstNeighbors r u).card + 1)
    (hi : ∀ u, d ≤ (incoming r u).card + 1)
    {X : Finset V} (hX : X.Nonempty) (hc : ClosedOut r X) : X = univ := by
  classical
  apply eq_univ_of_forall
  intro y
  by_contra hy
  have hc' : ClosedOut (fun u v => r v u) Xᶜ :=
    fun _ _ hu huv => mem_compl.mpr fun hv => (mem_compl.mp hu) (hc hv huv)
  have h₁ := closed_size (d := d-1) hr ht (fun u => Nat.sub_le_iff_le_add.mpr (ho u)) hX hc
  have h₂ := closed_size (d := d-1) (reverse_oriented hr) (reverse_free ht)
    (fun u => Nat.sub_le_iff_le_add.mpr (hi u)) ⟨y,mem_compl.mpr hy⟩ hc'
  rw [card_compl] at h₂
  omega

theorem remaining_cover [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (hn : Fintype.card V + 1 ≤ 3*d)
    (ho : ∀ u, d ≤ (firstNeighbors r u).card + 1)
    (hi : ∀ u, d ≤ (incoming r u).card + 1)
    (hb : ∀ u, (neutral r u).card ≤ (firstNeighbors r u).card) :
    ∀ y, ∃ v, Tight r v ∧ r v y := by
  obtain ⟨X,hX,hc,hcov⟩ := closed_cover hr ht hb
  obtain ⟨v,hv,_⟩ := hX (fun _ => 0)
  have h₁ := ho v
  have h₂ := card_le_card hv
  have he := full_closed hr ht hp hn ho hi (card_pos.mp (by omega : 0 < X.card)) hc
  exact fun y => hcov y (he.symm ▸ mem_univ y)

/-- Each other vertex shares an exact-degree predecessor with x. -/
theorem common_in (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (hn : Fintype.card V ≤ 3*d) (hd : Outside r d x) {y : V} (hy : y ≠ x) :
    Fintype.card V = 3*d ∧ ∃ a, RegularAt r d a ∧ r a x ∧ r a y := by
  classical
  let v : {t // t ≠ x} := ⟨y,hy⟩
  let : Nonempty {t // t ≠ x} := ⟨v⟩
  have hdeg := without_degrees hr hn hd
  obtain ⟨a,ha,hay⟩ := remaining_cover (without_oriented hr x) (without_free ht x)
    hp ((without_order x).le.trans hn) (fun u => (hdeg u).1) (fun u => (hdeg u).2.1)
    (fun u => (hdeg u).2.2.1) v
  obtain ⟨he,hax,hrg,_⟩ := (hdeg a).2.2.2 ha
  exact ⟨he,a,hrg,hax,hay⟩

/-- There is no hypothesis on either degree at x itself. -/
theorem both_sides (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (hn : Fintype.card V ≤ 3*d) (hd : Outside r d x) {y : V} (hy : y ≠ x) :
    Fintype.card V = 3*d ∧
    (∃ a, RegularAt r d a ∧ r a x ∧ r a y) ∧
    (∃ b, RegularAt r d b ∧ r x b ∧ r y b) := by
  obtain ⟨he,ha⟩ := common_in hr ht hp hn hd hy
  obtain ⟨_,b,hb,hxb,hyb⟩ := common_in (reverse_oriented hr) (reverse_free ht)
    hp hn hd.reverse hy
  exact ⟨he,ha,b,hb.symm,hxb,hyb⟩

end
end Triangle
