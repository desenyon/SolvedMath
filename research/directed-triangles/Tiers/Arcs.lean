import Triangle.Columns

/-! Projection to the original graph and the integer arc-weighted
inequality from Corollary 5.1(iii) of OpenAI's paper. For each target,
the copies reached by one tail form an initial segment. An upper bound
on all accessible segments suffices, so no maximum is required here. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

omit [Fintype V] in
theorem projected {W : Type*} [Fintype W] [Nonempty W] (hr : IsOriented r)
    (p : W → V) (A B : V → Finset W)
    (hp : ∀ v, ∀ a ∈ A v, r v (p a))
    (hs : ∀ v, A v ⊆ B v)
    (hn : ∀ v u, r v u → A u ⊆ B v) :
    ∃ v, 2 * (A v).card ≤ (B v).card := by
  classical
  let s : W → W → Prop := fun a b => b ∈ A (p a)
  have h : IsOriented s := IsOriented.of_asymmetric fun {a b} e f =>
    hr.asymmetric (hp (p a) b e) (hp (p b) a f)
  obtain ⟨a,ha⟩ := exists_goodVertex s h
  have h₁ : A (p a) ⊆ firstNeighbors s a := fun _ hb => mem_firstNeighbors.mpr hb
  have h₂ : secondNeighbors s a ⊆ B (p a) \ A (p a) := by
    intro b hb
    obtain ⟨_,hnab,c,hac,hcb⟩ := mem_secondNeighbors.mp hb
    exact mem_sdiff.mpr ⟨hn _ _ (hp _ _ hac) hcb, hnab⟩
  have hh := (card_le_card h₁).trans (ha.trans (card_le_card h₂))
  rw [card_sdiff_of_subset (hs _)] at hh
  have := card_le_card (hs (p a))
  exact ⟨p a,by omega⟩

theorem arc_bound [Nonempty V] (hr : IsOriented r)
    (b H : V → V → ℕ) (hp : ∀ v t, 0 < b v t → r v t)
    (hs : ∀ v t, b v t ≤ H v t)
    (hn : ∀ v u, r v u → ∀ t, b u t ≤ H v t) :
    ∃ v, 2 * (∑ t, b v t) ≤ ∑ t, H v t := by
  classical
  let k := ∑ v, ∑ t, H v t
  have hk (v t : V) : H v t ≤ k :=
    (single_le_sum (f := H v) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans
    (single_le_sum (f := fun u => ∑ i, H u i) (fun _ _ => Nat.zero_le _) (mem_univ v))
  let W := (_ : V) × Fin (k+1)
  let : Nonempty W := ⟨⟨Classical.arbitrary V,0⟩⟩
  let segment (m : ℕ) (hm : m ≤ k) : Finset (Fin (k+1)) :=
    Iio ⟨m,Nat.lt_succ_of_le hm⟩
  let A (v : V) : Finset W := univ.sigma (fun t => segment (b v t) ((hs v t).trans (hk v t)))
  let B (v : V) : Finset W := univ.sigma (fun t => segment (H v t) (hk v t))
  have ha (v : V) (a : W) : a ∈ A v ↔ a.2.val < b v a.1 := by
    unfold A segment
    rw [mem_sigma,mem_Iio, and_iff_right (mem_univ _)]
    rfl
  have hb (v : V) (a : W) : a ∈ B v ↔ a.2.val < H v a.1 := by
    unfold B segment
    rw [mem_sigma,mem_Iio, and_iff_right (mem_univ _)]
    rfl
  obtain ⟨v,hv⟩ := projected hr (fun a : W => a.1) A B
    (fun v a h => hp v _ ((Nat.zero_le _).trans_lt ((ha v a).mp h)))
    (fun v a h => (hb v a).mpr (lt_of_lt_of_le ((ha v a).mp h) (hs v _)))
    (fun v u h a h' => (hb v a).mpr (lt_of_lt_of_le ((ha u a).mp h') (hn v u h _)))
  unfold A B segment at hv
  rw [card_sigma,card_sigma] at hv
  exact ⟨v,by simpa only [Fin.card_Iio] using hv⟩

end
end Triangle
