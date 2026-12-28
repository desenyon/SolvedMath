module
public import N.Slots
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Paint
open Set
variable {α ι : Type} [Fintype ι]

open scoped Classical in
noncomputable def addOn (v : α → ℕ) (A : Set α) (x : α) :=
  if x ∈ A then v x + 1 else v x

def budget (q : ι → ℕ) (m : ι → α → ℕ) (w : α → ℕ) (x : α) :=
  w x + ∑ i, (q i - m i x)

structure Reserve (M : ι → Matroid α) (q : ι → ℕ) (m : ι → α → ℕ)
    (r b : α → ℕ) (F : ι → Row α) (a : ι → α → ℕ) : Prop where
  ext : ∀ i, ∃ p, Plan (M i) (q i) (m i) (F i) p
  size : ∀ i x, (F i x).card = r x
  low : ∀ i x p, Plan (M i) (q i) (m i) (F i) p →
    ∀ j, free (F i) p x j → r x + a i x ≤ j
  debt : ∀ x, b x ≤ ∑ i, a i x

variable {M : ι → Matroid α} {q : ι → ℕ} {m : ι → α → ℕ} {r b w : α → ℕ}
    {F : ι → Row α} {a : ι → α → ℕ} {A S : Set α}

theorem room (h : Reserve M q m r b F a) (d : ∀ i x, w x ≤ m i x)
    (x : α) (active : r x < w x) : r x + b x < budget q m w x := by
  apply Nat.add_lt_add_of_lt_of_le active
  refine (h.debt x).trans (Finset.sum_le_sum ?_)
  intro i _
  obtain ⟨p,hp⟩ := h.ext i
  have sub : p x \ F i x ⊆ Finset.Ico (r x + a i x) (q i) := by
    intro j hj
    have hx := Finset.mem_sdiff.mp hj
    exact Finset.mem_Ico.mpr ⟨h.low i x p hp j hx,hp.bound x j hx.1⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (hp.frozen x),hp.count,h.size,Nat.card_Ico] at le
  have := d i x
  omega

def realizes (M : ι → Matroid α) (q : ι → ℕ) (m : ι → α → ℕ)
    (r : α → ℕ) (F : ι → Row α) (a : ι → α → ℕ) (S : Set α) : Prop :=
  ∀ i, ∃ p, Plan (M i) (q i) (m i) (F i) p ∧ ∀ x ∈ S, free (F i) p x (r x + a i x)

theorem select [Fintype α] (h : Reserve M q m r b F a) (A : Set α) :
    ∃ S ⊆ A, realizes M q m r F a S ∧
      ∀ x ∈ A \ S, ¬ realizes M q m r F a (insert x S) := by
  let candidates := {S | S ⊆ A ∧ realizes M q m r F a S}
  have ne : candidates.Nonempty := by
    refine ⟨∅,empty_subset _,?_⟩
    intro i
    obtain ⟨p,hp⟩ := h.ext i
    exact ⟨p,hp,fun x hx => (notMem_empty x hx).elim⟩
  obtain ⟨S,ms⟩ := (Set.toFinite candidates).exists_maximal ne
  refine ⟨S,ms.1.1,ms.1.2,?_⟩
  intro x hx ok
  exact hx.2 (ms.2 ⟨insert_subset hx.1 ms.1.1,ok⟩ (subset_insert x S) (mem_insert x S))

theorem independent [Fintype α] (h : Reserve M q m r b F a)
    (hs : realizes M q m r F a S) (i : ι) : (M i).Indep S := by
  obtain ⟨p,hp,hu⟩ := hs i
  exact minimum_indep (u := fun x => r x + a i x) hp hu (fun x _ => h.low i x)

open scoped Classical in
noncomputable def freeze (F : ι → Row α) (r : α → ℕ) (a : ι → α → ℕ)
    (S : Set α) (i : ι) (x : α) : Finset ℕ :=
  if x ∈ S then insert (r x + a i x) (F i x) else F i x

omit [Fintype ι] in
theorem extends_plan (hs : realizes M q m r F a S) (i : ι) (p : Row α) :
    Plan (M i) (q i) (m i) (freeze F r a S i) p ↔
    Plan (M i) (q i) (m i) (F i) p ∧ ∀ x ∈ S, free (F i) p x (r x + a i x) := by
  classical
  constructor
  · intro hp
    refine ⟨⟨?_,hp.count,hp.bound,hp.good⟩,?_⟩
    · intro x j hj
      apply hp.frozen x
      by_cases hx : x ∈ S <;> simp [freeze,hx,hj]
    intro x hx
    obtain ⟨_,_,witness⟩ := hs i
    exact ⟨hp.frozen x (by simp [freeze,hx]),(witness x hx).2⟩
  rintro ⟨hp,hx⟩
  refine ⟨?_,hp.count,hp.bound,hp.good⟩
  intro x
  by_cases z : x ∈ S
  · rw [freeze,ite_eq_left z]
    exact Finset.insert_subset (hx x z).1 (hp.frozen x)
  simpa [freeze,z] using hp.frozen x

end Paint
