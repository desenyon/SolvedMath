import EightRows

/-! One block has a red element and d ordinary elements.
The first collection consists of all rows avoiding red and the full row.
The second consists of all rows containing red. -/
open Finset
namespace Frankl.Palette
abbrev Slot (d : ℕ) := Option (Fin d)
abbrev Parts (d : ℕ) := Finset (Finset (Slot d))
variable {d : ℕ}

def bare (s : Finset (Fin d)) : Finset (Slot d) := s.image some
def marked (s : Finset (Fin d)) : Finset (Slot d) := insert none (bare s)
def low (d : ℕ) : Parts d := insert univ (univ.image (bare (d := d)))
def high (d : ℕ) : Parts d := univ.image (marked (d := d))

@[simp] theorem in_bare {s : Finset (Fin d)} {j : Fin d} :
    some j ∈ bare s ↔ j ∈ s := by simp [bare]
@[simp] theorem not_bare (s : Finset (Fin d)) : none ∉ bare s := by simp [bare]
@[simp] theorem in_marked {s : Finset (Fin d)} {j : Fin d} :
    some j ∈ marked s ↔ j ∈ s := by simp [marked]
@[simp] theorem red_marked (s : Finset (Fin d)) : none ∈ marked s := mem_insert_self _ _

theorem bare_inj : Function.Injective (bare (d := d)) := by
  intro s t h
  ext i
  rw [← in_bare,← in_bare (s := t),h]

theorem marked_inj : Function.Injective (marked (d := d)) := by
  intro s t h
  ext i
  rw [← in_marked,← in_marked (s := t),h]

theorem not_full : (univ : Finset (Slot d)) ∉ univ.image bare := by
  intro h
  obtain ⟨s,_,e⟩ := mem_image.mp h
  exact not_bare s (by rw [e];exact mem_univ _)

theorem low_iff {s : Finset (Slot d)} : s ∈ low d ↔ s = univ ∨ none ∉ s := by
  rw [low,mem_insert]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact not_bare a
  intro n
  refine mem_image.mpr ⟨univ.filter (fun j => some j ∈ s),mem_univ _,?_⟩
  ext (_|i) <;> simp [n]

theorem high_iff {s : Finset (Slot d)} : s ∈ high d ↔ none ∈ s := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact red_marked a
  intro n
  refine mem_image.mpr ⟨univ.filter (fun j => some j ∈ s),mem_univ _,?_⟩
  ext (_|i) <;> simp [n]

theorem low_card (d : ℕ) : (low d).card = 2^d + 1 := by
  rw [low,card_insert_of_notMem not_full,card_image_of_injective _ bare_inj]
  simp

theorem high_card (d : ℕ) : (high d).card = 2^d := by
  rw [high,card_image_of_injective _ marked_inj]
  simp

theorem red_low (d : ℕ) : ∑ a ∈ low d, sign none a = 1 - (2:ℤ)^d := by
  rw [low,sum_insert not_full,sum_image bare_inj.injOn]
  simp [sign]
  ring

theorem red_high (d : ℕ) : ∑ a ∈ high d, sign none a = (2:ℤ)^d := by
  rw [high,sum_image marked_inj.injOn]
  simp [sign]

theorem cancel (j : Fin d) : ∑ s : Finset (Fin d), sign j s = 0 := by
  let e : Finset (Fin d) ≃ Finset (Fin d) :=
    ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  have h : (∑ s : Finset (Fin d), sign j s) = ∑ s : Finset (Fin d), - sign j s := by
    apply Fintype.sum_equiv e
    intro s
    change sign j s = -sign j sᶜ
    by_cases m : j ∈ s <;> simp [sign,m]
  rw [sum_neg_distrib] at h
  omega

theorem ordinary_low (j : Fin d) : ∑ a ∈ low d, sign (some j) a = 1 := by
  rw [low,sum_insert not_full,sum_image bare_inj.injOn]
  have e (s : Finset (Fin d)) : sign (some j) (bare s) = sign j s := by simp [sign]
  simp only [e,cancel,add_zero]
  simp [sign]

theorem ordinary_high (j : Fin d) : ∑ a ∈ high d, sign (some j) a = 0 := by
  rw [high,sum_image marked_inj.injOn]
  simpa only [sign,in_marked] using cancel j
end Frankl.Palette
