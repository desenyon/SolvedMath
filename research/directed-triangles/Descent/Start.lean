import Descent.Rules

/-! A column with a zero admits an occupied group with no occupied predecessor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem starts (hi : i ∈ S) (hz : 0 < Z i z) :
    ∃ a ∈ S, 0 < P a z ∧ ∀ u ∈ S, s u a → ¬0 < P u z := by
  classical
  let D := S.filter fun u => 0 < P u z
  have outside (u : W) (hu : u ∈ D) :
      u = i ∨ u ∈ leftRows s S i ∨ u ∈ absent s S i := by
    obtain ⟨hu,hp⟩ := mem_filter.mp hu
    by_cases he : u = i
    · exact .inl he
    by_cases e : s u i
    · exact .inr (.inl (mem_left.mpr ⟨hu,e⟩))
    exact .inr (.inr (mem_absent.mpr ⟨hu,mem_neutral.mpr
      ⟨Ne.symm he,e,fun k => h.prevent k hz hp⟩⟩))
  by_cases hn : (D ∩ absent s S i).Nonempty
  · obtain ⟨p,hp⟩ := h.wheel.source hi
    have hc : CompleteOn s (D ∩ absent s S i) := by
      rw [← h.wheel.first_shift hi hp]
      intro a ha b hb
      exact h.wheel.before p (mem_left.mp hp.1).1 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
    obtain ⟨v,hv⟩ := hc.source h.wheel.hr h.wheel.ht hn
    obtain ⟨hvd,hvn⟩ := mem_inter.mp hv.1
    obtain ⟨hvs,hvz⟩ := mem_filter.mp hvd
    obtain ⟨hne,hvi,hiv⟩ := mem_neutral.mp (mem_absent.mp hvn).2
    refine ⟨v,hvs,hvz,?_⟩
    intro u hu euv hup
    have hud : u ∈ D := mem_filter.mpr ⟨hu,hup⟩
    rcases outside u hud with rfl|hm|hm
    · exact hiv euv
    · have he := h.wheel.after u hu i (mem_right.mpr ⟨hi,(mem_left.mp hm).2⟩)
        v (mem_right.mpr ⟨hvs,euv⟩) hne
      exact he.elim hiv hvi
    exact h.wheel.hr.asymmetric euv (hv.2 u (mem_inter.mpr ⟨hud,hm⟩)
      (different h.wheel.hr euv))
  have hs (v) (hv : v ∈ D) : v = i ∨ v ∈ leftRows s S i := by
    rcases outside v hv with he|he|he
    · exact .inl he
    · exact .inr he
    exact (hn ⟨v,mem_inter.mpr ⟨hv,he⟩⟩).elim
  have hc : CompleteOn s D := by
    intro u hu v hv hne
    rcases hs u hu with rfl|u'
    · exact .inr (mem_left.mp ((hs v hv).resolve_left hne.symm)).2
    rcases hs v hv with rfl|v'
    · exact .inl (mem_left.mp u').2
    exact h.wheel.before i hi u u' v v' hne
  obtain ⟨w,hw,e⟩ := h.some_sender z
  obtain ⟨v,hv⟩ := hc.source h.wheel.hr h.wheel.ht ⟨w,mem_filter.mpr ⟨hw,e⟩⟩
  obtain ⟨hvs,hvz⟩ := mem_filter.mp hv.1
  exact ⟨v,hvs,hvz,fun u hu euv hu' => h.wheel.hr.asymmetric euv
    (hv.2 u (mem_filter.mpr ⟨hu,hu'⟩) (different h.wheel.hr euv))⟩

theorem full_before (ha : 0 < P a z) (stop : ∀ u ∈ S, s u a → ¬0 < P u z)
    (hu : i ∈ leftRows s S a) : N i z = Q := by
  obtain ⟨hi,e⟩ := mem_left.mp hu
  have := h.limits hi z
  have := stop i hi e
  have : ¬0 < Z i z := fun hz => h.prevent e hz ha
  omega

end Loads
end
end Triangle
