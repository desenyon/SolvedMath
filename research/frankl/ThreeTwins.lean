import SupportLoss

/-! A least frequent pivot in a least weighted failure has at least
three paired traces. Two light traces force a strict three-term chain. -/
open Finset
namespace Frankl.Twins
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {q : V → ℝ} {i j k : Views r x}

theorem extend (t : Table r) (a : Twin r x i) {S : Finset V}
    (u : ∃ b, r b = S) (n : x ∉ S) :
    ∃ l : Views r x, Twin r x l ∧ l.val = i.val ∪ S := by
  obtain ⟨⟨b,hb⟩,z,hz⟩ := a
  obtain ⟨c,hc⟩ := u
  obtain ⟨l,hl⟩ := t.join b c
  obtain ⟨m,hm⟩ := t.join z c
  have g : x ∉ r l := by rw [hl,hb,hc];simp [missing i.property,n]
  have e : r l ∈ traces r (kept r x) := mem_traces.mpr
    ⟨l,by rw [view,erase_eq_of_notMem g]⟩
  refine ⟨⟨_,e⟩,⟨⟨l,rfl⟩,m,?_⟩,?_⟩
  · change r m = insert x (r l)
    rw [hl,hm,hz,hb,insert_union]
  exact hl.trans (by rw [hb,hc])

theorem join (t : Table r) (a : Twin r x i) (b : Twin r x j) :
    ∃ l : Views r x, Twin r x l ∧ l.val = i.val ∪ j.val :=
  extend t a b.1 (missing j.property)

theorem Light.proper (f : Full r x k) (c : Common (P r x) q) (h : Light r w x q i) :
    i ≠ k := by
  rintro rfl
  have e := h.2.2
  rw [load_top f c] at e
  norm_num at e

theorem Light.small_union (f : Full r x k) (c : Common (P r x) q)
    (a : Light r w x q i) (b : Light r w x q j) : i.val ∪ j.val ⊂ k.val := by
  refine ⟨by rw [f.2];exact union_subset (view_sub i) (view_sub j),?_⟩
  intro h
  rw [f.2] at h
  have e := load_union c (Subset.antisymm (union_subset (view_sub i) (view_sub j)) h)
  linarith only [e,a.2.2,b.2.2]

theorem count_three (f : Full r x k) (c : Common (P r x) q)
    (d : i ≠ j) (a : Light r w x q i) (b : Light r w x q j) :
    3 ≤ (bothRows r x).card := by
  have sub : ({i,j,k} : Finset (Views r x)) ⊆ bothRows r x := by
    simp [insert_subset_iff,a.1,b.1,f.1]
  have g := card_le_card sub
  simpa [card_insert_of_notMem,d,a.proper f c,b.proper f c] using g

theorem chain (t : Rows r w) (f : Full r x k) (c : Common (P r x) q)
    (d : i ≠ j) (a : Light r w x q i) (b : Light r w x q j) :
    ∃ l m : Views r x, Light r w x q l ∧ Twin r x m ∧
      l.val ⊂ m.val ∧ m.val ⊂ k.val ∧ 0 < cheap r w x m := by
  obtain ⟨m,h,z⟩ := join t.table a.1 b.1
  have u : m.val ⊂ k.val := by rw [z];exact a.small_union f c b
  have e : i.val ⊆ m.val := by rw [z];exact subset_union_left
  have e' : j.val ⊆ m.val := by rw [z];exact subset_union_right
  have p := a.2.1.trans_le (cheap_mono t e h)
  by_cases l : m.val ⊆ i.val
  · exact ⟨j,m,b,h,⟨e',fun g => d (Subtype.ext (Subset.antisymm (e.trans g) (e'.trans l)))⟩,u,p⟩
  exact ⟨i,m,a,h,⟨e,l⟩,u,p⟩

theorem least_chain (b : Least r w) (l : Lowest r w x) :
    3 ≤ (bothRows r x).card ∧
    ∀ q, Common (P r x) q → ∃ i j k : Views r x,
      Light r w x q i ∧ Twin r x j ∧ Full r x k ∧
      i.val ⊂ j.val ∧ j.val ⊂ k.val ∧ 0 < cheap r w x j := by
  obtain ⟨k,f⟩ := full_lowest b l
  constructor
  · obtain ⟨q,c⟩ := (b.one_drop l.1).1
    obtain ⟨_,_,d,h,j⟩ := two_light b.rows f c (unpaid b.toFailure l.1 c)
    exact count_three f c d h j
  intro q c
  obtain ⟨_,_,d,h,j⟩ := two_light b.rows f c (unpaid b.toFailure l.1 c)
  obtain ⟨i,m,a,g,o,t,p⟩ := chain b.rows f c d h j
  exact ⟨i,m,k,a,g,f,o,t,p⟩
end
end Frankl.Twins
