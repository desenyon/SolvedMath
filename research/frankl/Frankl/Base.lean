import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Union-closed families and a two-coordinate restriction of a minimum obstruction. -/
open Finset
namespace Frankl
variable {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {x y : V}

def Closed (F : Finset (Finset V)) : Prop := ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → A ∪ B ∈ F

def hit (F : Finset (Finset V)) (x : V) := F.filter fun S => x ∈ S

def avoid (F : Finset (Finset V)) (x : V) := F.filter fun S => x ∉ S

def Active (F : Finset (Finset V)) : Prop := ∃ S ∈ F, ∃ x, x ∈ S

def Abundant (F : Finset (Finset V)) : Prop :=
  ∃ x, 0 < (hit F x).card ∧ F.card ≤ 2 * (hit F x).card

/-- The unrestricted target. A finite family of finite sets uses only finitely many elements. -/
def Conjecture : Prop := ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)),
  Closed F → Active F → Abundant F

structure Minimal (F : Finset (Finset V)) : Prop where
  closed : Closed F
  active : Active F
  bad : ¬ Abundant F
  smaller : ∀ G ⊆ F, G.card < F.card → Closed G → Active G → Abundant G

def Popular (F : Finset (Finset V)) (x : V) : Prop :=
  0 < (hit F x).card ∧ ∀ z, (hit F z).card ≤ (hit F x).card

@[simp] theorem mem_hit {S : Finset V} : S ∈ hit F x ↔ S ∈ F ∧ x ∈ S := mem_filter
@[simp] theorem mem_avoid {S : Finset V} : S ∈ avoid F x ↔ S ∈ F ∧ x ∉ S := mem_filter

theorem split_count (F : Finset (Finset V)) (x : V) :
    (hit F x).card + (avoid F x).card = F.card :=
  card_filter_add_card_filter_not (fun S => x ∈ S)

theorem minimal_exists (hc : Closed F) (ha : Active F) (hb : ¬Abundant F) :
    ∃ G ⊆ F, Minimal G := by
  classical
  let C := F.powerset.filter fun G => Closed G ∧ Active G ∧ ¬Abundant G
  have hf : F ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc,ha,hb⟩
  obtain ⟨G,hG,hm⟩ := exists_min_image C Finset.card ⟨_,hf⟩
  obtain ⟨hg,hc',ha',hb'⟩ := mem_filter.mp hG
  have hs := mem_powerset.mp hg
  refine ⟨G,hs,hc',ha',hb',?_⟩
  intro H hH hl hu hh
  by_contra hn
  exact (Nat.not_le_of_lt hl) (hm H
    (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hH hs),hu,hh,hn⟩))

theorem popular_exists (ha : Active F) : ∃ x, Popular F x := by
  obtain ⟨S,hs,x,hx⟩ := ha
  let U := F.biUnion id
  have hu : x ∈ U := mem_biUnion.mpr ⟨S,hs,hx⟩
  obtain ⟨y,_,hy⟩ := exists_max_image U (fun z => (hit F z).card) ⟨_,hu⟩
  have hp : 0 < (hit F x).card := card_pos.mpr ⟨S,mem_hit.mpr ⟨hs,hx⟩⟩
  refine ⟨y,hp.trans_le (hy x hu),?_⟩
  intro z
  by_cases h : 0 < (hit F z).card
  · obtain ⟨T,ht⟩ := card_pos.mp h
    exact hy z (mem_biUnion.mpr ⟨T,(mem_hit.mp ht).1,(mem_hit.mp ht).2⟩)
  omega

theorem Minimal.rare (h : Minimal F) (x : V) : 2 * (hit F x).card < F.card := by
  obtain ⟨S,hs,_⟩ := h.active
  have := card_pos.mpr (show F.Nonempty from ⟨S,hs⟩)
  by_contra hn
  exact h.bad ⟨x,by omega,by omega⟩

theorem Minimal.partner (h : Minimal F) (hp : Popular F x) :
    ∃ y, x ≠ y ∧ (avoid F x).card ≤ 2 * (hit (avoid F x) y).card := by
  have hs := split_count F x
  have hx := hp.1
  have hr := h.rare x
  have ha : Active (avoid F x) := by
    by_contra hn
    have he : avoid F x ⊆ {∅} := by
      intro S hS
      apply mem_singleton.mpr
      by_contra hne
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hne
      exact hn ⟨S,hS,z,hz⟩
    have hh := card_le_card he
    rw [card_singleton] at hh
    omega
  have hc : Closed (avoid F x) := by
    intro A ha B hb
    obtain ⟨hA,hxA⟩ := mem_avoid.mp ha
    obtain ⟨hB,hxB⟩ := mem_avoid.mp hb
    exact mem_avoid.mpr ⟨h.closed hA hB,by simp [hxA,hxB]⟩
  obtain ⟨y,hy,hf⟩ := h.smaller (avoid F x) (filter_subset _ _) (by omega) hc ha
  refine ⟨y,?_,hf⟩
  obtain ⟨S,hS⟩ := card_pos.mp hy
  obtain ⟨hS',hys⟩ := mem_hit.mp hS
  exact fun e => (mem_avoid.mp hS').2 (e.symm ▸ hys)

end Frankl
