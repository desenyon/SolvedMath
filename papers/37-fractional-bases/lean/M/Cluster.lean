module
public import M.Loads

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {V : I → D → ℂ} {b : I → Bool} {s T : Finset I} {i j : I}

def ClosedRows (V : I → D → ℂ) (b : I → Bool) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∉ s, weak (b i) (b j) (overlap (V i) (V j))

omit [Fintype I] in
theorem closed_sub (ht : ClosedRows V b T) (hs : ClosedRows V b s) :
    ClosedRows V b (T \ s) := by
  intro i hi j hj
  obtain ⟨a,c⟩ := mem_sdiff.mp hi
  by_cases h : j ∈ s
  · have f := hs j h i c
    rw [rev] at f
    unfold weak at *
    tauto
  exact ht i a j (fun e => hj (mem_sdiff.mpr ⟨e,h⟩))

theorem localize {d : I → ℝ} (hd : 0 < ∑ i, d i) (V : I → D → ℂ) (b : I → Bool) :
    ∃ T, ClosedRows V b T ∧ (∃ i ∈ T, 0 < d i) ∧
      ∀ s ⊆ T, s.Nonempty → ClosedRows V b s → 0 < ∑ j ∈ s, d j := by
  classical
  let F := univ.filter fun T : Finset I => ClosedRows V b T ∧ 0 < ∑ i ∈ T, d i
  have hF : univ ∈ F := mem_filter.mpr ⟨mem_univ _,fun _ _ j hj => (hj (mem_univ j)).elim,hd⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image F card ⟨_,hF⟩
  obtain ⟨ht,hpos⟩ := (mem_filter.mp hT).2
  have h : (∑ _i ∈ T, (0:ℝ)) < ∑ i ∈ T, d i := by simpa using hpos
  refine ⟨T,ht,exists_lt_of_sum_lt h,?_⟩
  intro s hs hn hc
  by_contra! bad
  have hp : 0 < ∑ i ∈ T \ s, d i := by
    rw [sum_sdiff_eq_sub hs]
    linarith
  have a := hmin _ (mem_filter.mpr ⟨mem_univ _,closed_sub ht hc,hp⟩)
  rw [card_sdiff_of_subset hs] at a
  have := card_le_card hs
  have := card_pos.mpr hn
  omega

def Close (V : I → D → ℂ) (i : I) (s : Finset I) :=
  ∀ j ∈ s, (99:ℝ)/100 ≤ overlap (V j) (V i)

theorem close_load (hs : i ∈ s) (hc : Close V i s) (h : 10000 ≤ s.card) :
    1000 ≤ load V i := by
  have he : (∑ _j ∈ s.erase i, ((99:ℝ)/100)^4) ≤ load V i := by
    refine (sum_le_sum (g:=fun j => overlap (V i) (V j)^4) ?_).trans ?_
    · intro j hj
      rw [rev]
      exact pow_le_pow_left₀ (by norm_num) (hc j (mem_of_mem_erase hj)) _
    · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ _))
        (fun _ _ _ => by positivity)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hs] at he
  have h' : (9999:ℝ) ≤ ↑(s.card-1) := by exact_mod_cast (show 9999 ≤ s.card-1 by omega)
  linarith

theorem grow (hV : ∀ k, normalized (V k)) (ht : ClosedRows V b T) (hi : i ∈ T)
    (bi : b i = false) (hl : load V i < 1000) :
    ∃ s ⊆ T, i ∈ s ∧ ClosedRows V b s ∧ s.card < 10000 ∧
      (∀ k ∈ s, b k = false) ∧ Close V i s := by
  classical
  let F := univ.filter fun s : Finset I =>
    s ⊆ T ∧ i ∈ s ∧ s.card ≤ 10000 ∧ (∀ k ∈ s, b k = false) ∧
    ∀ k ∈ s, 1 - (s.card:ℝ)/10^7 ≤ overlap (V k) (V i)
  have hF : {i} ∈ F := by
    apply mem_filter.mpr
    have e : overlap (V i) (V i) = 1 := by
      rw [overlap,show dot (V i) (V i) = 1 from hV i,norm_one]
    exact ⟨mem_univ _, singleton_subset_iff.mpr hi, mem_singleton_self _,by simp,
      by simpa using bi,by norm_num [e]⟩
  obtain ⟨s,hf,hm⟩ := exists_max_image F card ⟨_,hF⟩
  obtain ⟨hs,his,hk,hb,ha⟩ := (mem_filter.mp hf).2
  have hc : Close V i s := by
    intro k h
    have h' : (s.card:ℝ) ≤ 10000 := by exact_mod_cast hk
    linarith [ha k h]
  have hl' : s.card < 10000 := lt_of_not_ge fun e => hl.not_ge (close_load his hc e)
  refine ⟨s,hs,his,?_,hl',hb,hc⟩
  intro k hks j hj
  by_contra bad
  have hjt : j ∈ T := by_contra fun h => bad (ht k (hs hks) j h)
  unfold weak at bad
  simp only [not_or,not_le,Bool.not_eq_true] at bad
  have e : insert j s ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,insert_subset hjt hs,mem_insert_of_mem his,
      by rw [card_insert_of_notMem hj];omega,?_,?_⟩
    · intro l h
      rcases mem_insert.mp h with rfl | h
      · exact bad.2.1
      · exact hb _ h
    intro l h
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp h with rfl | h'
    · linarith [ha k hks,link (hV k) (hV l) (hV i) bad.2.2]
    · linarith [ha l h']
  have he := hm _ e
  rw [card_insert_of_notMem hj] at he
  omega

end Bases
