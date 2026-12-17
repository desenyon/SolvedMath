import Independent

/-! Integral dual weights without appeal to separation over the reals.
At a minimal family, each omitted row has a test strictly positive on
all other rows. Use such a test to make one more score vanish, then
lift a positive dependence from the smaller family. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S T : Finset V}

def Separates (r : V → V → Prop) (S : Finset V) :=
  ∀ x ∈ S, ∃ b, ∀ u ∈ S, u ≠ x → 0 < score r u b

theorem minimal_rows (h : Balanced r T) :
    ∃ S ⊆ T, Balanced r S ∧ Separates r S := by
  classical
  let C := T.powerset.filter (Tests r)
  have ht : Tests r T := by
    intro w
    by_contra hno
    have hp (u : V) (hu : u ∈ T) : 0 < score r u w :=
      lt_of_not_ge fun h => hno ⟨u,hu,h⟩
    obtain ⟨v,hv⟩ := h.nonempty
    exact (hp v hv).ne' (h.equal w (fun u hu => (hp u hu).le) v hv)
  obtain ⟨S,hS,hmin⟩ := exists_min_image C Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  obtain ⟨hst,htest⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hst
  obtain ⟨v,hv,_⟩ := htest (fun _ => 0)
  have hne : S.Nonempty := ⟨v,hv⟩
  have hsep : Separates r S := by
    intro x hx
    by_contra hn
    have he : Tests r (S.erase x) := by
      intro b
      by_contra hb
      exact hn ⟨b,fun u hu hux => lt_of_not_ge fun hle =>
        hb ⟨u,mem_erase.mpr ⟨hux,hu⟩,hle⟩⟩
    have := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x S).trans hs),he⟩)
    have := card_erase_add_one hx
    omega
  refine ⟨S,hs,⟨hne,?_⟩,hsep⟩
  intro w hw x hx
  obtain ⟨b,hb⟩ := hsep x hx
  let m := max 0 (1 - score r x b)
  have hm : 0 ≤ m := le_max_left _ _
  obtain ⟨u,hu,ht'⟩ := htest (b + fun v => m * w v)
  rw [score_add,score_scale] at ht'
  by_cases heq : u = x
  · subst u
    by_contra hneq
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score r x w by
      have := hw x hx
      omega) hm
    unfold m at *
    omega
  have := hb u hu heq
  have := Int.mul_nonneg hm (hw u hu)
  omega

def Vanishes (r : V → V → Prop) (Z : Finset V) (w : V → ℤ) :=
  ∀ u ∈ Z, score r u w = 0

theorem dependence (S : Finset V) (hne : S.Nonempty) (Z : Finset V)
    (hbal : ∀ w, Vanishes r Z w → (∀ u ∈ S, 0 ≤ score r u w) → Vanishes r S w)
    (hsep : ∀ x ∈ S, ∃ b, Vanishes r Z b ∧ ∀ u ∈ S, u ≠ x → 0 < score r u b) :
    ∃ q : V → ℤ, (∀ u ∈ S, 0 < q u) ∧
      ∀ w, Vanishes r Z w → ∑ u ∈ S, q u * score r u w = 0 := by
  classical
  induction S using Finset.induction_on generalizing Z with
  | empty => simp at hne
  | @insert x S hx ih =>
    have hx' := mem_insert_self x S
    by_cases hn : S.Nonempty
    · obtain ⟨b,hzb,hb⟩ := hsep x hx'
      have hb' (u : V) (hu : u ∈ S) := hb u (mem_insert_of_mem hu)
        (show u ≠ x from fun e => hx (e ▸ hu))
      let m := -score r x b
      have hm : 0 < m := by
        by_contra hno
        have hnon (u : V) (hu : u ∈ insert x S) : 0 ≤ score r u b := by
          rcases mem_insert.mp hu with he|hu
          · rw [he]; unfold m at hno; omega
          exact (hb' u hu).le
        obtain ⟨y,hy⟩ := hn
        exact (hb' y hy).ne' (hbal b hzb hnon y (mem_insert_of_mem hy))
      let f := fun w : V → ℤ => (fun v => m * w v) + (fun v => score r x w * b v)
      have hf (u : V) (w : V → ℤ) :
          score r u (f w) = m * score r u w + score r x w * score r u b := by
        unfold f
        rw [score_add,score_scale,score_scale]
      have hzf (w : V → ℤ) (hw : Vanishes r Z w) : Vanishes r (insert x Z) (f w) := by
        intro u hu
        rw [hf]
        rcases mem_insert.mp hu with he|hu
        · rw [he]
          unfold m
          rw [neg_mul,add_comm,mul_comm (score r x w),add_neg_cancel]
        rw [hw u hu,hzb u hu,mul_zero,mul_zero,add_zero]
      have hbsub (w : V → ℤ) (hw : Vanishes r (insert x Z) w)
          (hs : ∀ u ∈ S, 0 ≤ score r u w) : Vanishes r S w := by
        have hz : Vanishes r Z w := fun u hu => hw u (mem_insert_of_mem hu)
        have hnn (u : V) (hu : u ∈ insert x S) : 0 ≤ score r u w := by
          rcases mem_insert.mp hu with he|hu
          · rw [he, hw x (mem_insert_self _ _)]
          exact hs u hu
        exact fun u hu => hbal w hz hnn _ (mem_insert_of_mem hu)
      have hssub (v : V) (hv : v ∈ S) :
          ∃ b', Vanishes r (insert x Z) b' ∧ ∀ u ∈ S, u ≠ v → 0 < score r u b' := by
        obtain ⟨w,hw,hw'⟩ := hsep v (mem_insert_of_mem hv)
        refine ⟨f w,hzf w hw,?_⟩
        intro u hu huv
        rw [hf]
        exact add_pos (mul_pos hm (hw' u (mem_insert_of_mem hu) huv))
          (mul_pos (hw' x hx' (fun e => hx (e.symm ▸ hv))) (hb' u hu))
      obtain ⟨q,hq,hq'⟩ := ih hn (insert x Z) hbsub hssub
      let k := ∑ u ∈ S, q u * score r u b
      let Q := fun u => if u = x then k else m * q u
      have hQ (u : V) (hu : u ∈ S) : Q u = m * q u :=
        ite_eq_right (show u ≠ x from fun e => hx (e ▸ hu))
      refine ⟨Q,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with he|hu
        · rw [he,show Q x = k by simp [Q]]
          exact sum_pos (fun u hu => mul_pos (hq u hu) (hb' u hu)) hn
        rw [hQ u hu]
        exact mul_pos hm (hq u hu)
      intro w hw
      rw [sum_insert hx,show Q x = k by simp [Q]]
      unfold k
      rw [sum_mul,← sum_add_distrib]
      refine Eq.trans (sum_congr rfl ?_) (hq' _ (hzf w hw))
      intro u hu
      rw [hQ u hu,hf,mul_add,add_comm]
      congr 1 <;> ac_rfl
    · have heS := not_nonempty_iff_eq_empty.mp hn
      subst S
      refine ⟨fun _ => 1,fun _ _ => Int.zero_lt_one,?_⟩
      intro w hw
      have hz : score r x w = 0 := by
        by_cases hpos : 0 ≤ score r x w
        · exact hbal w hw (by simpa using hpos) x (by simp)
        have hw' : Vanishes r Z (fun v => (-1) * w v) :=
          fun u hu => by rw [score_scale,hw u hu,mul_zero]
        have he := hbal _ hw' (by intro u hu; simp at hu; subst u; rw [score_scale]; omega) x (by simp)
        rw [score_scale] at he
        omega
      simp [hz]

end
end Triangle
