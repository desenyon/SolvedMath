module
public import N.Response

@[expose] public section
namespace Paint
open Set
variable {α ι : Type}

open scoped Classical in
noncomputable def spend (v : α → ℕ) (A : Set α) (x : α) :=
  if x ∈ A then v x - 1 else v x

inductive Win (M : ι → Matroid α) : (α → ℕ) → (α → ℕ) → Prop where
  | play (need life : α → ℕ)
      (safe : ∀ x, 0 < need x → 0 < life x)
      (choose : Set α → Set α)
      (legal : ∀ A, choose A ⊆ A ∧ ∀ i, (M i).Indep (choose A))
      (cont : ∀ A : Set α, A.Nonempty → (∀ x ∈ A, 0 < need x) →
        Win M (spend need (choose A)) (spend life A)) :
      Win M need life

variable [Fintype α] [Fintype ι] {M : ι → Matroid α} {q : ι → ℕ} {m : ι → α → ℕ}
    {w : α → ℕ}

theorem strategy {r b : α → ℕ} (d : ∀ i x, w x ≤ m i x)
    (h : Maintain M q m r b) (need life : α → ℕ)
    (cn : ∀ x, need x = w x - r x)
    (cl : ∀ x, life x = budget q m w x - (r x + b x)) :
    Win M need life := by
  classical
  have safe (x : α) (hx : 0 < need x) : 0 < life x := by
    obtain ⟨_,_,inv⟩ := h
    rw [cn] at hx
    rw [cl]
    exact Nat.sub_pos_of_lt (room inv d x (by omega))
  choose f hf using respond h
  apply Win.play _ _ safe f (fun A => ⟨(hf A).1,(hf A).2.1⟩)
  intro A ne active
  have sub := (hf A).1
  refine strategy d (hf A).2.2 _ _ ?_ ?_
  · intro x
    by_cases hx : x ∈ f A <;> simp [spend,addOn,hx,cn]
    omega
  intro x
  by_cases hx : x ∈ f A
  · simp [spend,addOn,hx,sub hx,cl]
    omega
  by_cases ha : x ∈ A <;> simp [spend,addOn,hx,ha,cl]
  omega
termination_by ∑ x, life x
decreasing_by
  apply Finset.sum_lt_sum
  · intro x _
    simp only [spend]
    split <;> omega
  obtain ⟨z,hz⟩ := ne
  refine ⟨z,Finset.mem_univ _,?_⟩
  have := safe z (active z hz)
  simp only [spend,hz,ite_true]
  omega

end Paint
