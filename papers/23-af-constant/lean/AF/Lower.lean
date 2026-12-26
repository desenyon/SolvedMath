module
public import AF.Capacity

@[expose] public section
noncomputable section
namespace AF
open Finset Real Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
  {W : I → Sq I} {a : I → I → ℝ} {A : I → Sq I}

omit [DecidableEq I] in
theorem unit_less {v : I → ℝ} (hp : ∀ j, 0 < v j) (hs : ∑ j, v j = 1) (j : I) :
    v j < 1 := by
  obtain ⟨k,hk⟩ := exists_ne j
  rw [← hs]
  exact single_lt_sum hk (mem_univ _) (mem_univ _) (hp _) (fun l _ _ => (hp l).le)

theorem spectral_lower (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j)
    (hs : ∑ i, herm (W i) (a i) = 1) (ht : ∀ i, ∑ j, a i j = 1) :
    exp (∑ i, ∑ j, (1-a i j)*log (1-a i j)) ≤
      (disc (fun i => herm (W i) (a i))).re := by
  have hw : ∀ p, 0 < weights a p ∧ weights a p < 1 :=
    fun p => ⟨ha _ _,unit_less (ha _) (ht _) _⟩
  have h := capacity_bound (target_good hW ha) hw (initial_capacity hW ha hs ht)
  rw [extract,entropy,Fintype.sum_prod_type] at h
  simp only [cost,weights,sum_add_distrib,neg_add_cancel_left] at h
  exact h

theorem lower (h : ∀ i, (A i).PosDef) (ht : ∀ i, tr (A i) = 1)
    (hs : ∑ i, A i = 1) :
    exp (∑ i, (-1 + purity (A i)/4)) ≤ (disc A).re := by
  choose W a hW ha he using fun i => spectral_pos (h i)
  have ht' (i) : ∑ j, a i j = 1 := by rw [← herm_trace (hW i),← he,ht]
  have he' : A = fun i => herm (W i) (a i) := funext he
  rw [he'] at hs ⊢
  apply le_trans _ (spectral_lower hW ha hs ht')
  apply exp_le_exp.mpr
  apply sum_le_sum
  intro i _
  apply le_trans _ (sum_le_sum (fun j _ =>
    entropy_credit (ha i j).le (unit_less (ha i) (ht' i) j)))
  rw [sum_add_distrib,sum_neg_distrib,ht',← sum_div,herm_purity (hW i)]
