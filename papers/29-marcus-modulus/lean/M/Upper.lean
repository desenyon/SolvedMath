module
public import M.Rows
public import M.Compress

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Real

def ScalarGap (g : ℝ → ℝ) : Prop :=
  ∀ r m a : ℝ, 0 < r → 0 < m → m < 1 → 0 ≤ a → a ≤ m → a ≤ 1-m → a ≤ 1/4 →
    m*log r + bound3 m ((m+a)/2) - credit m a < g r

variable {I : Type} [Fintype I] [LinearOrder I]
namespace Law.Regular
variable {L : Law I} (R : L.Regular)
include R

theorem second (i : I) : ∃ j : I, i ≠ j ∧ ∀ k, k ≠ i → L.p i k ≤ L.p i j := by
  have hn : (univ.erase i).Nonempty := by
    by_contra hd
    have hs := L.p_sum i
    rw [←add_sum_erase univ _ (mem_univ i),not_nonempty_iff_eq_empty.mp hd,sum_empty] at hs
    have hh := (R.interior i).1
    unfold moved at hh
    linarith
  obtain ⟨j,hj,hm⟩ := exists_max_image _ (L.p i) hn
  exact ⟨j,Ne.symm (mem_erase.mp hj).1,fun k hk => hm k (mem_erase.mpr ⟨hk,mem_univ _⟩)⟩

theorem third {i j : I} (ne : i ≠ j) : ∃ k : I, i ≠ k ∧ j ≠ k := by
  by_contra! hd
  have dich (σ : Perm I) : (σ i = i ∧ σ j = j) ∨ (σ i = j ∧ σ j = i) := by
    by_cases e : i = σ i
    · exact Or.inl ⟨e.symm,(hd (σ j) (e ▸ σ.injective.ne ne)).symm⟩
    · have h := hd (σ i) e
      exact Or.inr ⟨h.symm,by
        by_contra hn
        exact σ.injective.ne ne (h.symm.trans (hd _ (Ne.symm hn)))⟩
  have he : L.fixedP i j + 3*L.swapP i j = 1+2*L.moved i := by
    unfold fixedP swapP moved
    rw [←L.avg_const 1]
    unfold pair p
    rw [←L.avg_mul,←L.avg_add,←L.avg_sub,←L.avg_mul,←L.avg_add]
    apply L.congr_avg
    intro σ
    rcases dich σ with ⟨u,v⟩|⟨u,v⟩ <;> norm_num [u,v,ne,ne.symm]
  linarith [R.four ne,(R.interior i).1]

theorem best {g : ℝ → ℝ} (gap : ScalarGap g) {r : ℝ} (hr : 0 < r)
    {i j : I} (ne : i ≠ j) (mx : ∀ k, k ≠ i → L.p i k ≤ L.p i j) :
    L.moved i * log r + entropy2 (L.moved i) + exposure (L.p i) -
      credit (L.moved i) (L.excess i j) < g r := by
  obtain ⟨k,ik,jk⟩ := R.third ne
  let m := L.moved i
  let a := max 0 (L.excess i j)
  have hm : 0 < m := (R.interior i).1
  have hu : m < 1 := (R.interior i).2
  have am : a ≤ m := max_le hm.le (by unfold excess; change 2*L.p i j - m ≤ m; linarith [show L.p i j ≤ m from L.p_le ne])
  have au : a ≤ 1-m := max_le (by linarith) (by unfold excess; change 2*L.p i j - m ≤ 1-m; linarith [R.half ne])
  have aq : a ≤ 1/4 := max_le (by norm_num) ((R.small ne).trans (R.quarter ne))
  have az : 0 ≤ a := le_max_left _ _
  have ec : credit m (L.excess i j) = credit m a := by
    rcases le_total 0 (L.excess i j) with h|h
    · rw [show a = L.excess i j from max_eq_right h]
    · simp [a,max_eq_left h,credit,show ¬ 3/20 ≤ L.excess i j by linarith]
  have cap (l : I) (hl : l ≠ i) : L.p i l ≤ (m+a)/2 := by
    have he : 2*L.p i j - m ≤ a := le_max_right _ _
    linarith [mx l hl]
  have ei : 1-L.p i i = m := rfl
  have ht := exposure_compress ne ik jk (L.p_nn i) (L.p_sum i) cap
    (by linarith) (by linarith)
  rw [ei,show L.p i i = 1-m by linarith] at ht
  have hh := gap r m a hr hm hu az am au aq
  unfold bound3 at hh
  change m * log r + entropy2 m + exposure (L.p i) - credit m _ < _
  rw [ec]
  linarith

theorem upper [Nonempty I] {g : ℝ → ℝ} (gap : ScalarGap g)
    {X : I → I → ℝ} {D : ℝ} (W : L.Weighted X D)
    {r : I → ℝ} (hr : ∀ i, 0 < r i) (er : ∀ i, ∑ j ∈ univ.erase i, X i j = r i) :
    log D < ∑ i, g (r i) := by
  choose j ne mx using R.second
  have h := R.corrected j ne
  rw [W.log_partition] at h
  have he (i : I) :
      (∑ k, L.p i k * log (X i k)) -
        ((∑ k, xl (L.p i k)) - exposure (L.p i) + credit (L.moved i) (L.excess i (j i)))
        < g (r i) := by
    have hh := row_bound i (L.p_nn i) (W.nn i) (W.support i) (L.p_sum i)
      (W.diag i) rfl (R.interior i).1 (er i) (hr i)
    have hv := R.best gap (hr i) (ne i) (mx i)
    unfold moved at *
    linarith
  have hc := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => he i)
  rw [sum_sub_distrib] at hc
  linarith

end Law.Regular
end Modulus
