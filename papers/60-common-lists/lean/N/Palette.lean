module
public import N.Protocol

@[expose] public section
namespace Paint
open Finset
variable {α β : Type} [LinearOrder β]

def index (P : Finset β) (b : β) := (P.filter (· < b)).card

theorem ordered {P : Finset β} {a b : β} (ha : a ∈ P) (lt : a < b) :
    index P a < index P b := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨h,k⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h, k.trans lt⟩
  intro rev
  exact lt_irrefl a (mem_filter.mp (rev (mem_filter.mpr ⟨ha,lt⟩))).2

variable [Fintype α]

theorem compress (D : ℕ) (L : α → Finset β) (size : ∀ x, D < (L x).card) :
    ∃ (read : α → ℕ → β) (rank : β → ℕ),
    (∀ x j, j ≤ D → read x j ∈ L x) ∧
    (∀ x u v, u < v → v ≤ D → rank (read x u) < rank (read x v)) ∧
    (∀ b, rank b ≤ Fintype.card α * (D+1)) := by
  classical
  let pick (x : α) (j : ℕ) : Fin (L x).card :=
    ⟨min j D, lt_of_le_of_lt (min_le_right _ _) (size x)⟩
  let read := fun x j => (L x).orderEmbOfFin rfl (pick x j)
  let P := univ.biUnion fun x => (range (D+1)).image (read x)
  refine ⟨read,index P,fun x j _ => orderEmbOfFin_mem _ _ _,?_,?_⟩
  · intro x u v hu hv
    apply ordered
    · exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨u,mem_range.mpr (by omega),rfl⟩⟩
    apply ((L x).orderEmbOfFin rfl).strictMono
    change min u D < min v D
    omega
  intro b
  calc
    _ ≤ P.card := card_filter_le _ _
    _ ≤ ∑ x : α, ((range (D+1)).image (read x)).card := card_biUnion_le
    _ ≤ ∑ _x : α, (D+1) := sum_le_sum fun x _ =>
      card_image_le.trans (by rw [card_range])
    _ = _ := by simp

end Paint
