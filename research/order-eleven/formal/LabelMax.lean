import BoardEleven

/-!
A maximal labeling exists by scanning the adjacency bits in order.
Keep the candidates with the current bit set whenever this is possible.
Compare the resulting labeling both with an explicit four-successor
labeling and with each of its transpositions.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Order11
noncomputable section
open scoped Classical

namespace Labeling

variable {V : Type} {r : V → V → Prop} {x y : ℕ → V}

/-- Lexicographic comparison of the two labelings along a prescribed
sequence of entries of the adjacency matrix. -/
def Ahead (r : V → V → Prop) (x y : ℕ → V) : List (ℕ × ℕ) → Prop
  | [] => True
  | (a,b)::l => (r (y a) (y b) → r (x a) (x b)) ∧
    ((r (x a) (x b) ↔ r (y a) (y b)) → Ahead r x y l)

theorem best (r : V → V → Prop) (l : List (ℕ × ℕ))
    (P : (ℕ → V) → Prop) (ne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → Ahead r x y l := by
  induction l generalizing P with
  | nil =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ _ => trivial⟩
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : ∃ x, P x ∧ r (x a) (x b)
    · obtain ⟨x,⟨hx,bit⟩,win⟩ := ih _ h
      exact ⟨x,hx,fun y hy => ⟨fun _ => bit,fun eq => win y ⟨hy,eq.mp bit⟩⟩⟩
    obtain ⟨x,hx,win⟩ := ih P ne
    exact ⟨x,hx,fun y hy => ⟨fun bit => False.elim (h ⟨y,hy,bit⟩),fun _ => win y hy⟩⟩

def Covers (x : ℕ → V) : Prop := ∀ v, ∃ i, i < 11 ∧ v = x i

theorem Covers.transpose (h : Covers x) {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    Covers (fun a => x (swap i j a)) := by
  intro v
  obtain ⟨a,ha,hv⟩ := h v
  have lt : swap i j a < 11 := by
    unfold swap
    split_ifs <;> assumption
  have eq : swap i j (swap i j a) = a := by
    unfold swap
    simp only [beq_iff_eq]
    split_ifs <;> omega
  exact ⟨swap i j a,lt,hv.trans (congrArg x eq.symm)⟩

theorem against_swap (i j : ℕ) (l : List (ℕ × ℕ))
    (cmp : Ahead r x (fun a => x (swap i j a)) l) :
    Wins (fun a b => r (x a) (x b)) i j l := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    exact ⟨cmp.1,fun eq => ih (cmp.2 eq)⟩

/-- An attainable outgoing edge forces both bits of its pair, since
the reverse edge is absent in both orientations of the labels. -/
theorem take_pair (hr : IsOriented r) {j : ℕ} {l : List (ℕ × ℕ)}
    (e : r (y 0) (y j)) (cmp : Ahead r x y ((0,j)::(j,0)::l)) :
    r (x 0) (x j) ∧ Ahead r x y l := by
  have bit := cmp.1 e
  have tail := cmp.2 (iff_of_true bit e)
  exact ⟨bit,tail.2 (iff_of_false (hr.asymmetric bit) (hr.asymmetric e))⟩

theorem first_four (hr : IsOriented r)
    (good : ∀ j : ℕ, 0 < j → j ≤ 4 → r (y 0) (y j))
    (cmp : Ahead r x y word) :
    ∀ j : ℕ, 0 < j → j ≤ 4 → r (x 0) (x j) := by
  unfold word at cmp
  obtain ⟨e1,t1⟩ := take_pair hr (good 1 (by decide) (by decide)) cmp
  obtain ⟨e2,t2⟩ := take_pair hr (good 2 (by decide) (by decide)) t1
  obtain ⟨e3,t3⟩ := take_pair hr (good 3 (by decide) (by decide)) t2
  have e4 := t3.1 (good 4 (by decide) (by decide))
  intro j pos small
  have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> assumption

theorem anchor [Fintype V] (k : Packed r) (n : Fintype.card V = 11) :
    ∃ y, Covers y ∧ ∀ j : ℕ, 0 < j → j ≤ 4 → r (y 0) (y j) := by
  obtain ⟨T,_,size⟩ := exists_subset_card_eq
    (show 10 ≤ (univ : Finset V).card by rw [card_univ,n];decide)
  obtain ⟨v,hv⟩ := Nine.hits k.reflects T 3 size
  have four : 4 ≤ (firstNeighbors r v).card :=
    le_trans hv (card_le_card (filter_subset _ _))
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq four
  have nv : v ∉ S := fun h => k.oriented.loopless v (mem_firstNeighbors.mp (sub h))
  let D := univ \ insert v S
  have sd : D.card = 6 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem nv,sz,card_univ,n]
  let L := v :: (S.toList ++ D.toList)
  have len : L.length = 11 := by simp [L,sz,sd]
  let y := fun j => L.getD j v
  have val (j) (hj : j < L.length) : y j = L[j] := by
    simp [y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  refine ⟨y,?_,?_⟩
  · intro w
    have mem : w ∈ L := by
      simp only [L,D,List.mem_cons,List.mem_append,mem_toList,mem_sdiff,mem_univ,mem_insert]
      tauto
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
    exact ⟨j,by omega,e.symm.trans (val j hj).symm⟩
  intro j pos small
  cases j with
  | zero => omega
  | succ i =>
    have hi : i < S.toList.length := by rw [length_toList,sz];omega
    have z : y 0 = v := List.getD_cons_zero
    rw [z,val (i+1) (by omega)]
    unfold L
    rw [List.getElem_cons_succ,List.getElem_append_left hi]
    exact mem_firstNeighbors.mp (sub (mem_toList.mp (List.getElem_mem hi)))

end Labeling

open Labeling
theorem labelMax {V : Type} [Fintype V] {r : V → V → Prop}
    (k : Packed r) (n : Fintype.card V = 11) : Nonempty Opt := by
  obtain ⟨y,hy,good⟩ := anchor k n
  obtain ⟨x,hx,win⟩ := best r word Covers ⟨y,hy⟩
  have all (v) : v = x 0 ∨ v = x 1 ∨ v = x 2 ∨ v = x 3 ∨ v = x 4 ∨
      v = x 5 ∨ v = x 6 ∨ v = x 7 ∨ v = x 8 ∨ v = x 9 ∨ v = x 10 := by
    obtain ⟨i,hi,e⟩ := hx v
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [e]
  exact ⟨⟨⟨V,inferInstance,r,k,n,x,all⟩,first_four k.oriented good (win y hy),
    fun i j hi hj => against_swap i j word (win _ (hx.transpose hi hj))⟩⟩

end
end Triangle.Strict.Order11
