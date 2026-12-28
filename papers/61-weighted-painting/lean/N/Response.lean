module
public import N.Reserve

@[expose] public section
namespace Paint
open Set
variable {α ι : Type} [Fintype ι]
variable {M : ι → Matroid α} {q : ι → ℕ} {m : ι → α → ℕ} {r b : α → ℕ}
    {F : ι → Row α} {a : ι → α → ℕ} {A S : Set α}

theorem advance (h : Reserve M q m r b F a) (hs : realizes M q m r F a S)
    (maximal : ∀ x ∈ A \ S, ¬ realizes M q m r F a (insert x S)) :
    ∃ a', Reserve M q m (addOn r S) (addOn b (A \ S)) (freeze F r a S) a' := by
  classical
  let G := freeze F r a S
  let still (i : ι) (x : α) :=
    ∃ p, Plan (M i) (q i) (m i) (G i) p ∧ free (F i) p x (r x + a i x)
  let a' := fun i x => if still i x then a i x else a i x + 1
  refine ⟨a',?_,?_,?_,?_⟩
  · intro i
    obtain ⟨p,hp⟩ := hs i
    exact ⟨p,(extends_plan hs i p).mpr hp⟩
  · intro i x
    by_cases hx : x ∈ S
    · obtain ⟨_,_,hu⟩ := hs i
      rw [freeze,ite_eq_left hx,Finset.card_insert_of_notMem (hu x hx).2,h.size]
      simp [addOn,hx]
    simp [addOn,hx,freeze,h.size]
  · intro i x p hp j hj
    obtain ⟨old,hu⟩ := (extends_plan hs i p).mp hp
    have hj' : free (F i) p x j := by
      refine ⟨hj.1,fun t => hj.2 ?_⟩
      by_cases hx : x ∈ S <;> simp [freeze,hx,t]
    have le := h.low i x p old j hj'
    by_cases hx : x ∈ S
    · have yes : still i x := ⟨p,hp,hu x hx⟩
      have ne : j ≠ r x + a i x := fun e => hj.2 (by simp [freeze,hx,e])
      simp only [a',yes,addOn,hx,ite_true]
      omega
    simp only [addOn,hx,ite_false]
    by_cases st : still i x
    · simpa [a',st] using le
    have ne : j ≠ r x + a i x := fun e => st ⟨p,hp,e ▸ hj'⟩
    simp only [a',st,ite_false]
    omega
  intro x
  have weak (i : ι) (_ : i ∈ Finset.univ) : a i x ≤ a' i x := by
    simp only [a']
    split <;> omega
  by_cases hx : x ∈ A \ S
  · have missing : ∃ i, ¬still i x := by
      by_contra! all
      apply maximal x hx
      intro i
      obtain ⟨p,hp,freeX⟩ := all i
      obtain ⟨old,hu⟩ := (extends_plan hs i p).mp hp
      refine ⟨p,old,?_⟩
      intro y hy
      rcases hy with rfl|ys
      · exact freeX
      exact hu _ ys
    obtain ⟨i,hi⟩ := missing
    have inc : (∑ j, a j x) < ∑ j, a' j x :=
      Finset.sum_lt_sum weak ⟨i,Finset.mem_univ _,by simp [a',hi]⟩
    simpa [addOn,hx] using Nat.succ_le_of_lt (lt_of_le_of_lt (h.debt x) inc)
  simpa [addOn,hx] using (h.debt x).trans (Finset.sum_le_sum weak)

def Maintain (M : ι → Matroid α) (q : ι → ℕ) (m : ι → α → ℕ)
    (r b : α → ℕ) : Prop := ∃ F a, Reserve M q m r b F a

theorem respond [Fintype α] (h : Maintain M q m r b) (A : Set α) :
    ∃ S ⊆ A, (∀ i, (M i).Indep S) ∧
      Maintain M q m (addOn r S) (addOn b (A \ S)) := by
  obtain ⟨_,_,inv⟩ := h
  obtain ⟨S,sub,ok,maximal⟩ := select inv A
  exact ⟨S,sub, independent inv ok,_,advance inv ok maximal⟩

end Paint
