module
public import M.Law

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

def signal (i b x y : I) (τ σ : Perm I) (k : I) : ℝ :=
  if τ b < τ i ∧ σ b = x ∧ free τ σ i y ∧ k ≠ y then 1 else 0

omit [Fintype I] in
theorem signal_past {σ ρ τ : Perm I} {i : I} (h : Past τ i σ ρ) (b x y k : I) :
    signal i b x y τ σ k = signal i b x y τ ρ k := by
  by_cases e : τ b < τ i
  · simp only [signal,past_free h,h b e]
  · simp [signal,e]

omit [Fintype I] in
theorem signal_nn (i b x y : I) (τ σ : Perm I) (k : I) : 0 ≤ signal i b x y τ σ k := by
  unfold signal; split <;> norm_num

theorem stock_cap {v : I → ℝ} (hn : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1)
    {τ σ : Perm I} {i b x : I} (hb : τ b < τ i) (he : σ b = x) :
    stock v τ σ i ≤ 1-v x := by
  have h : ¬ free τ σ i x := by simp [free,←he,hb.not_ge]
  unfold stock
  rw [←add_sum_erase univ _ (mem_univ x)]
  have e : available v τ σ i x = 0 := by simp [available,h]
  rw [e,zero_add,←ht,←sum_erase_eq_sub (mem_univ x)]
  apply sum_le_sum
  intro k _
  unfold available
  split
  · exact le_rfl
  · exact hn k

theorem signal_cost {i b x y : I} (bi : b ≠ i) (xy : x ≠ y) (σ : Perm I) :
    mean (fun τ => signal i b x y τ σ (σ i)) =
      (if σ b = x ∧ σ i ≠ y then (1:ℝ) else 0)/6 := by
  by_cases e : σ b = x
  · by_cases f : σ i = y
    · simp [signal,e,f,mean_const]
    have by' : b ≠ σ.symm y := fun h => xy (by rw [←e,h,apply_symm_apply])
    have iy : i ≠ σ.symm y := fun h => f (by rw [h,apply_symm_apply])
    simp only [e,f,ne_eq,not_false_eq_true,and_self,ite_true]
    rw [←one_sixth bi by' iy]
    apply mean_congr
    intro τ
    have iff' : τ i ≤ τ (σ.symm y) ↔ τ i < τ (σ.symm y) :=
      ⟨fun h => lt_of_le_of_ne h (τ.injective.ne iy),fun h => h.le⟩
    simp [signal,free,e,f,iff']
  · simp [signal,e,mean_const]

def triggered (i b x y : I) (v : I → ℝ) (σ τ : Perm I) :=
  ∑ k, available v τ σ i k * signal i b x y τ σ k

theorem triggered_nn {v : I → ℝ} (hn : ∀ j, 0 ≤ v j) (i b x y : I) (σ τ : Perm I) :
    0 ≤ triggered i b x y v σ τ :=
  sum_nonneg fun _ _ => mul_nonneg (available_nn hn _ _ _ _) (signal_nn _ _ _ _ _ _ _)

theorem triggered_average {v : I → ℝ} (hn : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1)
    {i b x y : I} (bi : b ≠ i) (xy : x ≠ y) {σ : Perm I} (e : σ b = x) (f : σ i = y) :
    (1-v x-v y)/6 ≤ mean (triggered i b x y v σ) := by
  let S := (univ.erase x).erase y
  have hS : ∑ k ∈ S, v k = 1-v x-v y := by
    unfold S
    rw [sum_erase_eq_sub (by simp [xy.symm]),sum_erase_eq_sub (mem_univ x),ht]
  unfold triggered
  rw [←hS,sum_div,mean_sum]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S) _)
  · apply sum_le_sum
    intro k hk
    obtain ⟨ky,kx,_⟩ := by simpa only [S,mem_erase] using hk
    have bk : b ≠ σ.symm k := fun h => kx (by rw [←e,h,apply_symm_apply])
    have ik : i ≠ σ.symm k := fun h => ky (by rw [←f,h,apply_symm_apply])
    rw [show v k/6 = v k * (1/6) by ring,←one_sixth bi bk ik,←mean_mul]
    apply mean_mono
    intro τ
    split
    next h =>
      have hy : free τ σ i y := by simp [free,←f]
      have hk : free τ σ i k := h.2.le
      simp [available,hk,signal,h.1,e,hy,ky]
    next =>
      rw [mul_zero]
      exact mul_nonneg (available_nn hn _ _ _ _) (signal_nn _ _ _ _ _ _ _)
  · intro k
    rw [←mean_const (I:=Perm I) 0]
    exact mean_mono fun τ => mul_nonneg (available_nn hn _ _ _ _) (signal_nn _ _ _ _ _ _ _)

end Modulus
