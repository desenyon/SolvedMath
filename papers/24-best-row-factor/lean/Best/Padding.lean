module
public import Best.Profile

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {n k : ℕ}

def supported (b q : Fin n → ℝ) := ∀ j, b j = 0 → q j = 0

def nguyen (b : Fin n → ℝ) :=
  if ∑ j, b j = 0 then 0 else
  exp (sSup {v | ∃ q, prob q ∧ supported b q ∧ objective b q = v})

theorem avg_restrict (f : Fin k ↪ Fin n) (g : Fin n → ℝ)
    (h : ∀ j, g j ≠ 0 → ∃ t, f t = j) (i : Fin k) :
    avg (fun π => log (mass g π (f i))) =
    avg (fun ρ => log (mass (fun t => g (f t)) ρ i)) := by
  apply order_avg f.injective
  intro π ρ hh
  have hs : (tail ρ i).image f ⊆ tail π (f i) := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact (in_tail _ _ _).mpr ((hh _ _).mpr ((in_tail _ _ _).mp ht))
  have he : ∑ j ∈ (tail ρ i).image f, g j = mass g π (f i) := by
    refine sum_subset hs ?_
    intro j hj hn; by_contra he
    obtain ⟨t,rfl⟩ := h j he
    exact hn (mem_image.mpr ⟨t,(in_tail _ _ _).mpr ((hh _ _).mp
      ((in_tail _ _ _).mp hj)),rfl⟩)
  rw [←he,sum_image f.injective.injOn]
  rfl

theorem restrict_obj {a : Fin k → ℝ} {b q : Fin n → ℝ} (f : Fin k ↪ Fin n)
    (hf : ∀ i, b (f i) = a i) (h : ∀ j, q j ≠ 0 → ∃ t, f t = j) :
    objective a (fun i => q (f i)) = objective b q := by
  let z := fun j => q j * (log (b j) + avg (fun π => log (mass q π j)) - log (q j))
  have hs : ∑ j ∈ univ.image f, z j = objective b q := by
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    have he : q j = 0 := by
      by_contra hn; obtain ⟨t,rfl⟩ := h j hn; exact hj (mem_image_of_mem _ (mem_univ t))
    simp [z,he]
  rw [←hs,sum_image f.injective.injOn]
  apply sum_congr rfl
  intro i _
  unfold z
  rw [hf,avg_restrict f q h]

theorem nguyen_pad {a : Fin k → ℝ} {b : Fin n → ℝ} [Nonempty (Fin k)]
    (ha : ∀ i, 0 < a i) (hp : Pad a b) : nguyen b = R a := by
  classical
  have hn : ∑ j, b j ≠ 0 := by
    rw [←pad_sum hp]
    exact (sum_pos (fun j _ => ha j) univ_nonempty).ne'
  obtain ⟨f,hf,hc⟩ := hp
  have he : {v | ∃ q, prob q ∧ supported b q ∧ objective b q = v} =
      {v | ∃ q, prob q ∧ objective a q = v} := by
    ext v
    constructor
    · rintro ⟨q,hq,hs,rfl⟩
      have hh (j : Fin n) (h : q j ≠ 0) : ∃ i, f i = j :=
        hc j (fun e => h (hs j e))
      have hpq : Pad (fun i => q (f i)) q := ⟨f,fun _ => rfl,hh⟩
      exact ⟨_,⟨fun i => hq.1 (f i),(pad_sum hpq).trans hq.2⟩,restrict_obj f hf hh⟩
    · rintro ⟨p,hp,rfl⟩
      let q := fun j => ∑ i, if f i = j then p i else 0
      have heq (t : Fin k) : q (f t) = p t := by simp [q,f.injective.eq_iff]
      have hh (j : Fin n) (h : q j ≠ 0) : ∃ i, f i = j := by
        by_contra! hn'
        exact h (by simp [q,hn'])
      have hpad : Pad p q := ⟨f,heq,hh⟩
      refine ⟨q,⟨fun j => sum_nonneg ?_,(pad_sum hpad).symm.trans hp.2⟩,?_,?_⟩
      · intro i _; exact ite_nonneg (hp.1 i) le_rfl
      · intro j hj; by_contra hz
        obtain ⟨i,rfl⟩ := hh j hz
        exact (ha i).ne' ((hf i).symm.trans hj)
      · rw [←restrict_obj f hf hh,show (fun i => q (f i)) = p from funext heq]
  simp only [nguyen,hn,↓reduceIte,he,R]
end Best
