import Frontiers.Equality

/-! Semantic link between the incidence test and the forbidden subgraph.
The leaves may have edges among themselves. -/
noncomputable section
namespace Palette
open Finset Stars
variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype C] [DecidableEq C] (G : Host V E) (k : ℕ)

def monochromatic (x : E → C) : Prop :=
  ∃ (i : V) (c : C) (L : Finset V), L.card = k+1 ∧ i ∉ L ∧
    ∀ j ∈ L, ∃ e, G.links e i j ∧ x e = c

def leaves (x : E → C) (i : V) (c : C) :=
  ((G.inc univ i).filter fun e => x e = c).image (G.other i)

omit [Fintype V] [Fintype C] in
lemma leaves_card (x : E → C) (i c) :
    (leaves G x i c).card = ((G.inc univ i).filter fun e => x e = c).card := by
  apply card_image_of_injOn
  intro e he f hf h
  apply G.simple
  rw [G.ends _ i e (mem_filter.mp he).1,G.ends _ i f (mem_filter.mp hf).1,h]

omit [Fintype V] [Fintype C] in
lemma mem_leaves (x : E → C) (i c j) :
    j ∈ leaves G x i c ↔ ∃ e, G.links e i j ∧ x e = c := by
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := mem_image.mp h
    obtain ⟨t,hx⟩ := mem_filter.mp he
    rcases (mem_filter.mp t).2 with rfl|rfl
    · exact ⟨e,Or.inl ⟨rfl,by simpa [Host.other] using hj⟩,hx⟩
    exact ⟨e,Or.inr ⟨by simpa [Host.other,(G.loopless e).symm] using hj,rfl⟩,hx⟩
  rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩,hx⟩
  · exact mem_image.mpr ⟨e,by simp [Host.inc,hx],by simp [Host.other]⟩
  exact mem_image.mpr ⟨e,by simp [Host.inc,hx],by simp [Host.other,(G.loopless e).symm]⟩

theorem forbidden_iff (x : E → C) : valid C k G x ↔ ¬ monochromatic G k x := by
  constructor
  · rintro h ⟨i,c,L,size,_,p⟩
    have t := card_le_card (show L ⊆ leaves G x i c from
      fun j hj => (mem_leaves G x i c j).mpr (p j hj))
    have a := h i (mem_univ _) c (mem_univ _)
    rw [leaves_card,size] at t
    exact (Nat.not_succ_le_self k) (t.trans a)
  intro h i _ c _
  rw [← leaves_card]
  by_contra! large
  obtain ⟨L,sub,size⟩ := exists_subset_card_eq
    (show k+1 ≤ (leaves G x i c).card from large)
  apply h
  refine ⟨i,c,L,size,?_,fun j hj => (mem_leaves G x i c j).mp (sub hj)⟩
  intro hit
  obtain ⟨e,p,_⟩ := (mem_leaves G x i c i).mp (sub hit)
  exact Four.loop G univ i ((G.adjacent i i).mpr ⟨e,p⟩)
end Palette

namespace Four
open Stars Filter Topology

theorem finite_lower (n : ℕ) : 384080^(n/10) ≤ Palette.M Bool 3 n := by
  have h := Palette.combine Bool 3 (10*(n/10)) (n%10)
  rw [show 10*(n/10)+n%10 = n by omega,exact_multiple] at h
  exact (Nat.le_mul_of_pos_right _ (Palette.one_le Bool 3 _)).trans h

/-- The four assertions of Theorem 1, with no external numerical inputs. -/
theorem main {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Host V E) :
    Palette.count Bool 3 G ^ 10 ≤ 384080 ^ Fintype.card V ∧
    (Palette.count Bool 3 G ^ 10 = 384080 ^ Fintype.card V ↔
      ∀ i, Four.covered (G.nb Finset.univ) i) ∧
    (∀ n, Palette.M Bool 3 (10*n) = 384080^n) ∧
    Tendsto (fun n : ℕ => (Palette.M Bool 3 n : ℝ)^(1/(n:ℝ))) atTop
      (𝓝 ((384080:ℝ)^(1/10:ℝ))) :=
  ⟨sharp_upper G, equality G, exact_multiple, growth⟩

/-- Strict bounds for the printed growth constant. -/
theorem decimal :
    (361778013 : ℝ) / 100000000 < (384080:ℝ)^(1/10:ℝ) ∧
    (384080:ℝ)^(1/10:ℝ) < (361778014 : ℝ) / 100000000 := by
  have e : ((384080:ℝ)^(1/10:ℝ))^10 = 384080 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  constructor
  · by_contra! h
    have u := pow_le_pow_left₀ (by positivity) h 10
    rw [e] at u
    norm_num at u
  · by_contra! h
    have u := pow_le_pow_left₀ (by positivity) h 10
    rw [e] at u
    norm_num at u
end Four
