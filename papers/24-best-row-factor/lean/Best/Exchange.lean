module
public import Best.Window

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ} {a x : Fin k → ℝ} (D : Table a x n)

theorem weight_flip (A : Mat n) (τ : Order n) {i b : Fin n} (hne : i ≠ b) :
    weight A τ * (A i (τ b) * A b (τ i)) =
    weight A (τ * swap i b) * (A i (τ i) * A b (τ b)) := by
  let s := (univ.erase i).erase b
  have hm : b ∈ univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hf (ρ : Order n) : weight A ρ =
      (∏ u ∈ s, A u (ρ u)) * A b (ρ b) * A i (ρ i) := by
    unfold s weight
    rw [prod_erase_mul _ _ hm,prod_erase_mul _ _ (mem_univ i)]
  have he : (∏ u ∈ s, A u ((τ * swap i b) u)) = ∏ u ∈ s, A u (τ u) := by
    refine prod_congr rfl fun u hu => ?_
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hu).2).1
      (mem_erase.mp hu).1]
  rw [hf,hf (τ * swap i b),he,Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right]
  ring

variable {π σ : Order n} {i b : Fin n}

theorem flip_mem (hi : i ∈ D.M) (hb : b ∈ D.M) (h : lastTwo (window D σ i b) i b π)
    {τ : Order n} (hτ : τ ∈ block (live D) (past D π i) σ)
    (hp : 0 < D.A i (τ b)) (hq : 0 < D.A b (τ i)) :
    τ * swap i b ∈ block (live D) (past D π i) σ := by
  have htt := (live_iff D τ).mp (mem_filter.mp hτ).1
  refine mem_filter.mpr ⟨(live_iff _ _).mpr ?_,(hist_eq _ _ _).mpr ?_⟩
  · intro u
    by_cases hui : u = i
    · simpa [hui] using hp
    by_cases hub : u = b
    · simpa [hub] using hq
    simpa [swap_apply_of_ne_of_ne hui hub] using htt u
  · intro u hu
    have hni : u ≠ i := fun e => by subst u; simp [past] at hu
    have hnb : u ≠ b := fun e => by subst u; simp [past_mark D π hi,hb,h.1.not_gt] at hu
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hni hnb]
    exact (hist_eq _ _ _).mp (mem_filter.mp hτ).2 u hu

def splitProb (u v : ℝ) := u / (u + v)

theorem act_both (hσ : σ ∈ live D) (hi : i ∈ D.M) (hb : b ∈ D.M)
    (h : lastTwo (window D σ i b) i b π)
    (ha : 0 < D.A i (σ b)) (hc : 0 < D.A b (σ i)) :
    act D π σ i = splitProb (D.A i (σ i)*D.A b (σ b)) (D.A i (σ b)*D.A b (σ i)) := by
  have hne : i ≠ b := fun e => h.1.ne (congrArg π e)
  have hw := (live_iff D σ).mp hσ
  let F := block (live D) (past D π i) σ
  let P := F.filter (fun τ => τ i = σ i)
  let Q := F.filter (fun τ => ¬τ i = σ i)
  let v := D.A i (σ b)*D.A b (σ i)
  let u := D.A i (σ i)*D.A b (σ b)
  have vp : 0 < v := mul_pos ha hc
  have up : 0 < u := mul_pos (hw _) (hw _)
  have he (τ : Order n) (ht : τ ∈ P) : τ i = σ i ∧ τ b = σ b := by
    obtain ⟨hm,hj⟩ := mem_filter.mp ht
    exact (options D hi h hm).resolve_right fun q => σ.injective.ne hne (hj.symm.trans q.1)
  have he' (τ : Order n) (ht : τ ∈ Q) : τ i = σ b ∧ τ b = σ i := by
    obtain ⟨hm,hj⟩ := mem_filter.mp ht
    exact (options D hi h hm).resolve_left fun q => hj q.1
  have hf : (∑ τ ∈ P, weight D.A τ) * v = (∑ τ ∈ Q, weight D.A τ) * u := by
    rw [sum_mul,sum_mul]
    apply sum_bij' (fun τ _ => τ * swap i b) (fun τ _ => τ * swap i b)
    · intro τ ht
      obtain ⟨h1,h2⟩ := he τ ht
      refine mem_filter.mpr ⟨flip_mem D hi hb h (mem_filter.mp ht).1
        (by rw [h2]; exact ha) (by rw [h1]; exact hc),?_⟩
      rw [Perm.mul_apply,swap_apply_left,h2]
      exact σ.injective.ne hne.symm
    · intro τ ht
      obtain ⟨h1,h2⟩ := he' τ ht
      refine mem_filter.mpr ⟨flip_mem D hi hb h (mem_filter.mp ht).1
        (by rw [h2]; exact hw _) (by rw [h1]; exact hw _),?_⟩
      rw [Perm.mul_apply,swap_apply_left,h2]
    · intro τ _; simp [mul_assoc]
    · intro τ _; simp [mul_assoc]
    · intro τ ht
      have e := weight_flip D.A τ hne
      rw [(he τ ht).1,(he τ ht).2] at e
      exact e
  have ht := total_pos _ _ (live_weight D) (past D π i) hσ
  have hc' : 0 < u+v := add_pos up vp
  unfold act chance
  change _ = u/(u+v)
  rw [div_eq_div_iff ht.ne' hc'.ne']
  unfold total
  rw [block_insert]
  have hsum : (∑ τ ∈ P, weight D.A τ) + ∑ τ ∈ Q, weight D.A τ =
      ∑ τ ∈ F, weight D.A τ := sum_filter_add_sum_filter_not _ _ _
  change (∑ τ ∈ P, weight D.A τ)*(u+v) = u * (∑ τ ∈ F, weight D.A τ)
  rw [←hsum,mul_add,hf]; ring

end Best
