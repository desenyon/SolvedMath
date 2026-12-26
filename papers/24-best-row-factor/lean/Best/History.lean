module
public import Best.Base

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable (S : Finset (Perm I)) (w : Perm I → ℝ)

def hist (s : Finset I) (σ : Perm I) (j : I) := if j ∈ s then σ j else j

omit [Fintype I] in
theorem hist_eq (s : Finset I) (τ σ : Perm I) :
    hist s τ = hist s σ ↔ ∀ j ∈ s, τ j = σ j := by
  constructor
  · intro h j hj
    simpa [hist,hj] using congrFun h j
  · intro h; funext j
    by_cases hj : j ∈ s
    · simp [hist,hj,h j hj]
    · simp [hist,hj]

def block (s : Finset I) (σ : Perm I) := S.filter (fun τ => hist s τ = hist s σ)

def total (s : Finset I) (σ : Perm I) := ∑ τ ∈ block S s σ, w τ

def chance (s : Finset I) (σ : Perm I) (i : I) :=
  total S w (insert i s) σ / total S w s σ

theorem total_pos (hw : ∀ τ ∈ S, 0 < w τ) (s : Finset I) {σ : Perm I} (hσ : σ ∈ S) :
    0 < total S w s σ :=
  sum_pos (fun τ h => hw τ (mem_filter.mp h).1) ⟨σ,mem_filter.mpr ⟨hσ,rfl⟩⟩

theorem chance_pos (hw : ∀ τ ∈ S, 0 < w τ) (s : Finset I) {σ : Perm I} (hσ : σ ∈ S)
    (i : I) : 0 < chance S w s σ i :=
  div_pos (total_pos S w hw _ hσ) (total_pos S w hw _ hσ)

theorem block_insert (s : Finset I) (i : I) (σ : Perm I) :
    block S (insert i s) σ = (block S s σ).filter fun τ => τ i = σ i := by
  ext τ
  simp [block,hist_eq,and_left_comm,and_comm]

theorem refine_bound (hw : ∀ τ ∈ S, 0 < w τ) (s : Finset I) (i : I)
    (r : Perm I → ℝ) (h : ∀ σ ∈ S, ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧
      ∑ j, p j ≤ 1 ∧ ∀ τ ∈ block S s σ, r τ = p (τ i)) :
    ∑ σ ∈ S, w σ * (r σ / chance S w s σ i) ≤ ∑ σ ∈ S, w σ := by
  rw [←sum_fiberwise S (hist s),←sum_fiberwise S (hist s) w]
  refine sum_le_sum ?_
  intro y _
  by_cases he : (S.filter fun τ => hist s τ = y).Nonempty
  · obtain ⟨σ,hσ⟩ := he
    obtain ⟨hs,hy⟩ := mem_filter.mp hσ
    obtain ⟨p,hp,hsum,hr⟩ := h σ hs
    rw [←hy]
    change ∑ τ ∈ block S s σ, _ ≤ total S w s σ
    rw [← sum_fiberwise (block S s σ) (fun τ => τ i)]
    calc
      _ ≤ ∑ j, p j * total S w s σ := by
        apply sum_le_sum
        intro j _
        let B := (block S s σ).filter fun τ => τ i = j
        have hm := total_pos S w hw s hs
        by_cases hb : B.Nonempty
        · have hpos : 0 < ∑ τ ∈ B, w τ := sum_pos
            (fun τ hτ => hw τ (mem_filter.mp (mem_filter.mp hτ).1).1) hb
          apply le_of_eq
          calc
            _ = ∑ τ ∈ B, w τ * (p j / ((∑ ρ ∈ B, w ρ) / total S w s σ)) := by
              apply sum_congr rfl
              intro τ hτ
              obtain ⟨ht,hj⟩ := mem_filter.mp hτ
              have heq : block S s τ = block S s σ := by
                unfold block; rw [(mem_filter.mp ht).2]
              have hi : block S (insert i s) τ = B := by
                rw [block_insert,heq,hj]
              rw [hr τ ht,hj,chance,total,total,hi,heq]
              rfl
            _ = _ := by rw [←sum_mul]; field_simp
        · change (∑ τ ∈ B, _) ≤ _
          rw [not_nonempty_iff_eq_empty.mp hb,sum_empty]
          exact mul_nonneg (hp j) hm.le
      _ ≤ _ := by rw [←sum_mul]; exact mul_le_of_le_one_left
                        (total_pos S w hw s hs).le hsum
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,sum_empty]

def prior (r : I → ℕ) (i : I) := univ.filter fun j => r j < r i

omit [DecidableEq I] in
@[simp] theorem in_prior (r : I → ℕ) (i j : I) :
    j ∈ prior r i ↔ r j < r i := by simp [prior]

theorem telescope (r : I → ℕ) (hr : Function.Injective r) (f : Finset I → ℝ)
    (s : Finset I) (h : ∀ i ∈ s, ∀ j, r j < r i → j ∈ s) :
    ∑ i ∈ s, (f (insert i (prior r i)) - f (prior r i)) = f s - f ∅ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image s r he
      have eq : prior r i = s.erase i := by
        ext j
        rw [in_prior,mem_erase]
        exact ⟨fun hj => ⟨fun e => hj.ne (congrArg r e),h i hi j hj⟩,
          fun hj => lt_of_le_of_ne (hm j hj.2) (hr.ne hj.1)⟩
      have hs : ∀ u ∈ s.erase i, ∀ j, r j < r u → j ∈ s.erase i := by
        intro u hu j hj
        rw [←eq,in_prior] at hu ⊢
        exact hj.trans hu
      rw [←sum_erase_add _ _ hi,ih _ (erase_ssubset hi) hs,eq,insert_erase hi]
      ring
    · rw [not_nonempty_iff_eq_empty.mp he]; simp

theorem chain (hw : ∀ τ ∈ S, 0 < w τ) (r : I → ℕ) (hr : Function.Injective r)
    {σ : Perm I} (hσ : σ ∈ S) :
    ∑ i, log (chance S w (prior r i) σ i) = log (w σ) - log (∑ τ ∈ S, w τ) := by
  have hfull : block S univ σ = {σ} := by
    ext τ
    simp only [block,mem_filter,hist_eq,mem_univ,forall_const,mem_singleton]
    exact ⟨fun h => Equiv.ext h.2,by rintro rfl; exact ⟨hσ,fun _ => rfl⟩⟩
  have hzero : block S ∅ σ = S := by ext τ; simp [block,hist_eq]
  have hl (i : I) : log (chance S w (prior r i) σ i) =
      log (total S w (insert i (prior r i)) σ) - log (total S w (prior r i) σ) :=
    log_div (total_pos S w hw _ hσ).ne' (total_pos S w hw _ hσ).ne'
  simp_rw [hl]
  rw [telescope r hr (fun t => log (total S w t σ)) _ (fun _ _ _ _ => mem_univ _)]
  simp [total,hfull,hzero]

end Best
