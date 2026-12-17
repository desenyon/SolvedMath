import Balance

/-! Reduce the original claim to positive weighted tables with a
specified bottom row, simultaneous finite tests and additional restrictions. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {d : ℝ}

structure Screened (r : X → Finset V) (w : X → ℝ) : Prop extends Refined r w where
  positive : ∀ i, 0 < w i
  empty : ∃ i j, r i = ∅ ∧ r j ≠ ∅ ∧ w i = w j
  tests : ∃ p, Law r p ∧ (∀ x ∈ ground r, 1 ≤ 7*((ground r).card:ℝ)*p x) ∧ TestAll r p
  pivots : ∀ x ∈ ground r, ∃ p, Law r p ∧ 7*p x = 1 ∧ TestOne r x p
  quantitative_gap : ∀ a, Capped r w a → ∀ x ∈ ground r,
    ∃ d, Bottom (lowerRow r x) (pairedTest r w x) d ∧
     a - freq r w x + variation r w x + (d - atRow r w ∅) ≤ 7*a - 3*size w
  equality : (∀ x ∈ ground r, 7*freq r w x ≤ 3*size w) →
    Flat r w ∧ (∀ x ∈ ground r, Avoids r w x) ∧
    (∀ p, Everywhere r p → 7 * mean (ground r) p (countIn r univ) =
      3 * (univ : Finset X).card)

theorem Least.screened (b : Least r w) (pos : ∀ i, 0 < w i)
    (bot : ∃ i j, r i = ∅ ∧ r j ≠ ∅ ∧ w i = w j) : Screened r w := by
  obtain ⟨p,a⟩ := b.everywhere
  refine ⟨b.refined,pos,bot,⟨p,b.table.everywhere_iff.mp a⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨q,c⟩ := b.pinned hx
    have m : Anchored r x q := ⟨c.toLaw,c.at_pivot.ge,c.safe⟩
    exact ⟨q,c.toLaw,c.at_pivot,(b.table.anchored_iff.mp m).2.2⟩
  · intro a h x hx
    obtain ⟨e,k⟩ := b.paired_bottom hx
    exact ⟨e,k,b.avoid_bound h hx k⟩
  intro cap
  let k : Boundary r w := ⟨b,cap⟩
  exact ⟨k.flat,fun _ => k.avoids,fun _ => k.all_unit⟩

theorem Least.screen_pad (b : Least r w) (h : Bottom r w d) :
    Screened (padded r w) (padMass r w d) := by
  apply (b.pad h).screened
  · rintro (_|i)
    · exact h.pos
    exact i.property.2
  obtain ⟨i,m,e⟩ := h.attained
  exact ⟨none,some ⟨i,m⟩,rfl,m.1,e.symm⟩

def ScreenedCase : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℝ),
    Screened r w → ∃ y ∈ ground r, size w ≤ 2 * freq r w y

theorem screened_iff : Conjecture ↔ ScreenedCase := by
  constructor
  · intro h V X _ _ r w a
    exact sevenths_iff.mp h V X r w a.toRefined
  intro h
  by_contra hn
  obtain ⟨V,X,d,f,r,w,b⟩ := choose_least hn
  obtain ⟨e,k⟩ := b.rows.bottom b.top_positive
  obtain ⟨y,hy,z⟩ := h V _ _ _ (b.screen_pad k)
  have bad := (b.pad k).rare y hy
  rw [score_freq] at bad
  exact bad.not_ge (sub_nonneg.mpr z)
end
end Frankl
