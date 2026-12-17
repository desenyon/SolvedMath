import Tiers.Common

/-! Choose a minimal nonempty set witnessing the arc inequalities.
Each nonnegative test on this set vanishes there. In particular, every
nonempty part sharing a common target has a predecessor outside that
part, still in the set. This prohibits deleting even the last part. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T D : Finset V} {z : V}

structure Residual (r : V → V → Prop) (T : Finset V) : Prop where
  nonempty : T.Nonempty
  equal : ∀ f, Attains r f → (∀ v ∈ T, 0 ≤ f v) → ∀ v ∈ T, f v = 0

theorem residual [Nonempty V] (hr : IsOriented r) : ∃ T, Residual r T := by
  classical
  let good (U : Finset V) := ∀ f, Attains r f → ∃ v ∈ U, f v ≤ 0
  let C : Finset (Finset V) := univ.filter good
  have hall : good univ := by
    intro f hf
    obtain ⟨v,hv⟩ := hf.witness hr
    exact ⟨v,mem_univ _,hv⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image C Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hall⟩⟩
  have ht := (mem_filter.mp hT).2
  have hz : Attains r (fun _ => 0) := by
    refine ⟨fun _ _ => 0,fun _ _ => 0,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨v,hv,_⟩ := ht _ hz
  refine ⟨T,⟨v,hv⟩,?_⟩
  intro f hf hnon a ha
  let U := T.filter fun u => f u = 0
  have hu : good U := by
    intro g hg
    obtain ⟨p,_,hp⟩ := exists_min_image T g ⟨v,hv⟩
    let n := (1 - g p).toNat
    obtain ⟨u,hum,hgu⟩ := ht _ (hg.add (hf.scale n))
    have hmin' := hp u hum
    have hfu : f u = 0 := by
      have := hnon u hum
      by_contra hn
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f u by omega) (Int.natCast_nonneg n)
      unfold n at *
      omega
    rw [hfu,mul_zero,add_zero] at hgu
    exact ⟨u,mem_filter.mpr ⟨hum,hfu⟩,hgu⟩
  have he : U = T := eq_of_subset_of_card_le (filter_subset _ _)
    (hmin U (mem_filter.mpr ⟨mem_univ _,hu⟩))
  exact (mem_filter.mp (show a ∈ U from he.symm ▸ ha)).2

namespace Residual
variable (h : Residual r T)
include h

theorem enters (hd : D.Nonempty) (hs : D ⊆ T) (hz : ∀ u ∈ D, r u z) :
    ∃ v ∈ T, v ∉ D ∧ ∃ u ∈ D, r v u := by
  classical
  by_contra hn
  let b := fun v => if v ∈ D then 1 else (0 : ℕ)
  let H := fun v => if v ∈ T ∧ v ∉ D then 0 else (1 : ℕ)
  have hp (v : V) (hv : 0 < b v) : r v z := by
    by_cases hm : v ∈ D
    · exact hz v hm
    simp [b,hm] at hv
  have hself (v : V) : b v ≤ H v := by
    by_cases hm : v ∈ D <;> simp [b,H,hm]
  have hnext (v u : V) (he : r v u) : b u ≤ H v := by
    by_cases hm : u ∈ D
    · have : ¬(v ∈ T ∧ v ∉ D) := fun k => hn ⟨v,k.1,k.2,u,hm,he⟩
      simp [b,H,hm,this]
    simp [b,hm]
  have hh := target r z b H hp hself hnext
  have hnn (v : V) (hv : v ∈ T) : 0 ≤ 2 * (b v : ℤ) - H v := by
    by_cases hm : v ∈ D <;> simp [b,H,hv,hm]
  obtain ⟨a,ha⟩ := hd
  have he := h.equal _ hh hnn a (hs ha)
  simp [b,H,ha] at he

theorem outside (hd : ∀ u ∈ D, r u z)
    (hp : ∀ v ∈ T, ∀ u ∈ D, r v u → v ∈ D) : ∀ u ∈ T, u ∉ D := by
  classical
  intro u hu hmem
  obtain ⟨v,hv,hn,w,hw,he⟩ := h.enters
    (show (T ∩ D).Nonempty from ⟨u,mem_inter.mpr ⟨hu,hmem⟩⟩)
    inter_subset_left (fun i hi => hd i (mem_inter.mp hi).2)
  exact hn (mem_inter.mpr ⟨hv,hp v hv w (mem_inter.mp hw).2 he⟩)

theorem tight (hr : IsOriented r) (ht : ¬HasTriangle r) (hm : ∀ v, 0 ≤ margin r v) :
    ∀ v ∈ T, margin r v = 0 := by
  have ha := ordinary hr ht (fun _ => 1) (fun _ => by decide)
  simp only [constant_score,mul_one] at ha
  exact h.equal _ ha (fun v _ => hm v)

theorem balanced (hr : IsOriented r) (ht : ¬HasTriangle r) (hm : ∀ v, 0 ≤ margin r v) :
    Balanced r T := by
  classical
  refine ⟨h.nonempty,?_⟩
  intro w hw a ha
  obtain ⟨u,_⟩ := h.nonempty
  obtain ⟨p,_,hp⟩ := exists_min_image univ w (show (univ : Finset V).Nonempty from ⟨u,mem_univ _⟩)
  let b : V → ℤ := w + fun _ => -w p
  have hb (v : V) : 0 ≤ b v := by
    have := hp v (mem_univ v)
    simp [b,this]
  have he (v : V) (hv : v ∈ T) : score r v b = score r v w := by
    unfold b
    rw [score_add,constant_score,h.tight hr ht hm v hv,zero_mul,add_zero]
  rw [← he a ha]
  exact h.equal _ (ordinary hr ht b hb) (fun v hv => (he v hv).symm ▸ hw v hv) a ha

end Residual
end
end Triangle
