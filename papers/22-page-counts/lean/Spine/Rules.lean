module
public import Spine.Budget

@[expose] public section
namespace Spine
open Finset Real
variable {C : Type} [Fintype C] [Inhabited C] [DecidableEq C] {k d n : ℕ} {b : Bool}

def states (b : Bool) (C : Type) [Fintype C] [DecidableEq C] (k : ℕ) :
    Family C k := univ.filter fun x => b = true → Function.Injective x

def pool (b : Bool) (x : Fin k → C) : Finset C :=
  if b then univ \ univ.image x else univ

def palette (b : Bool) (k d : ℕ) := d + if b then k else 0

def Can (b : Bool) (C : Type) [Fintype C] [DecidableEq C] (k n : ℕ) :=
  ∃ (p : Fin n → (Fin k → C) → C)
    (g : Fin k → (Fin k → C) → (Fin n → C) → C),
    (∀ i x z y, (∀ j, j ≠ i → x j = z j) → g i x y = g i z y) ∧
    ∀ x ∈ states b C k, ∀ y, (∀ j, y j ∈ pool b x) →
      (∃ j, p j x = y j) ∨ ∃ i, g i x y = x i

omit [Inhabited C] in
theorem pool_iff {a : C} {x : Fin k → C} :
    a ∈ pool b x ↔ (b = true → ∀ i, x i ≠ a) := by
  cases b <;> simp [pool]

omit [Inhabited C] in
theorem proper_game : Can true C k n ↔ Wins C k n := by
  simp only [Can,Wins,states,mem_filter,mem_univ,true_and,pool_iff,true_implies]
  constructor
  · rintro ⟨p,g,h,w⟩
    exact ⟨p,g,h,fun x y hx hy => w x hx y fun j i => hy i j⟩
  rintro ⟨p,g,h,w⟩
  exact ⟨p,g,h,fun x hx y hy => w x y hx fun i j => hy j i⟩

omit [Inhabited C] in
theorem pool_size (hq : Fintype.card C = palette b k d)
    {x} (hx : x ∈ states b C k) : #(pool b x) = d := by
  cases b
  · simpa [pool,palette] using hq
  have hi := (mem_filter.mp hx).2 rfl
  simp [pool,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hi,hq,palette]

theorem legal_cap (hq : Fintype.card C = palette b k d)
    (x) (hx : x ∈ states b C k) : #(starSet (states b C k) x) ≤ k*d := by
  apply star_cap
  intro i
  rw [← pool_size hq hx]
  apply card_le_card_of_injOn (fun y => y i)
  · intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    apply pool_iff.mpr
    intro hb j hj
    by_cases e : j=i
    · apply hne
      funext l
      by_cases hl : l=i
      · subst j; subst l; exact hj.symm
      exact hide_iff.mp he _ hl
    exact e ((mem_filter.mp hy).2 hb ((hide_iff.mp he _ e).trans hj))
  intro y hy z hz he
  funext j
  by_cases e : j=i
  · subst j; exact he
  exact hide_iff.mp ((mem_filter.mp (mem_erase.mp hy).2).2.trans
    (mem_filter.mp (mem_erase.mp hz).2).2.symm) _ e

omit [Inhabited C] in
theorem decode_exists (hq : Fintype.card C = palette b k d) [Nonempty C] :
    ∃ L : (Fin k → C) → Fin d → C, ∀ x ∈ states b C k, ∀ a ∈ pool b x, ∃ j, L x j = a := by
  classical
  let e := fun x (hx : x ∈ states b C k) =>
    Fintype.equivFinOfCardEq (show Fintype.card (pool b x) = d by simpa using pool_size hq hx)
  refine ⟨fun x j => if hx : x ∈ states b C k then ((e x hx).symm j).val
    else Classical.arbitrary C,?_⟩
  intro x hx a ha
  exact ⟨e x hx ⟨a,ha⟩,by simp [hx]⟩
