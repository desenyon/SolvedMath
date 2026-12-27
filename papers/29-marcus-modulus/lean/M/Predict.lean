module
public import M.Mean

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real

theorem log_score {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a → 0 < b) : a * (log b - log a) ≤ b - a := by
  rcases ha.eq_or_lt with e|h
  · subst a; simpa using hb
  have hl := log_le_sub_one_of_pos (div_pos (hp h) h)
  rw [log_div (hp h).ne' h.ne'] at hl
  apply le_trans (mul_le_mul_of_nonneg_left hl ha)
  exact le_of_eq (by field_simp)

theorem log_budget {J : Type} [Fintype J] {a b : J → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hp : ∀ j, 0 < a j → 0 < b j)
    (hs : ∑ j, b j ≤ ∑ j, a j) :
    ∑ j, a j * (log (b j) - log (a j)) ≤ 0 := by
  apply le_trans (sum_le_sum (s := univ) (fun j _ => log_score (ha j) (hb j) (hp j)))
  rwa [sum_sub_distrib,sub_nonpos]

variable {I : Type} [Fintype I] [LinearOrder I]

def Past (τ : Perm I) (i : I) (σ ρ : Perm I) := ∀ k, τ k < τ i → σ k = ρ k

structure Predictor (τ : Perm I) where
  prob : Perm I → I → I → ℝ
  nn : ∀ σ i j, 0 ≤ prob σ i j
  budget : ∀ σ i, ∑ j, prob σ i j ≤ 1
  causal : ∀ {σ ρ i}, Past τ i σ ρ → ∀ j, prob σ i j = prob ρ i j

variable {τ : Perm I}

theorem Predictor.subtree (Q : Predictor τ) (s : Finset I) (F : Finset (Perm I))
    (hF : ∀ σ ∈ F, ∀ ρ ∈ F, ∀ k ∉ s, σ k = ρ k) :
    ∑ σ ∈ F, ∏ i ∈ s, Q.prob σ i (σ i) ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases F.eq_empty_or_nonempty with rfl|⟨σ,hσ⟩
    · simp
    rcases s.eq_empty_or_nonempty with rfl|hs
    · have he : F = {σ} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨hσ,fun ρ hρ => Equiv.ext fun k => hF ρ hρ σ hσ k (by simp)⟩
      simp [he]
    obtain ⟨i,hi,mi⟩ := exists_min_image s τ hs
    rw [←sum_fiberwise F (fun ρ => ρ i)]
    apply le_trans _ (Q.budget σ i)
    apply sum_le_sum
    intro j _
    let G := F.filter fun ρ => ρ i = j
    have hG : ∀ ρ ∈ G, ∀ ξ ∈ G, ∀ k ∉ s.erase i, ρ k = ξ k := by
      intro ρ hρ ξ hξ k hk
      obtain ⟨hr,er⟩ := mem_filter.mp hρ
      obtain ⟨hx,ex⟩ := mem_filter.mp hξ
      by_cases hki : k = i
      · subst k; exact er.trans ex.symm
      exact hF ρ hr ξ hx k (fun h => hk (mem_erase.mpr ⟨hki,h⟩))
    have hsub := ih _ (erase_ssubset hi) G hG
    apply le_trans _ (mul_le_of_le_one_right (Q.nn σ i j) hsub)
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro ρ hρ
    obtain ⟨hr,er⟩ := mem_filter.mp hρ
    have same : Past τ i ρ σ := fun k hk => hF ρ hr σ hσ k (fun h => hk.not_ge (mi k h))
    rw [←mul_prod_erase _ _ hi,er,Q.causal same]

theorem Predictor.total (Q : Predictor τ) :
    ∑ σ, ∏ i, Q.prob σ i (σ i) ≤ 1 :=
  Q.subtree univ univ (by simp)

theorem Predictor.log_bound (Q : Predictor τ) {w : Perm I → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (ht : ∑ σ, w σ = 1)
    (hp : ∀ σ, 0 < w σ → ∀ i, 0 < Q.prob σ i (σ i)) :
    ∑ σ, w σ * ((∑ i, log (Q.prob σ i (σ i))) - log (w σ)) ≤ 0 := by
  have h := log_budget hw (fun σ => prod_nonneg (s := univ) (fun i _ => Q.nn σ i (σ i)))
    (fun σ hs => prod_pos (fun i _ => hp σ hs i)) (ht.symm ▸ Q.total)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro σ _
  rcases (hw σ).eq_or_lt with e|hs
  · rw [←e,zero_mul,zero_mul]
  rw [log_prod (fun i _ => (hp σ hs i).ne')]

end Modulus
