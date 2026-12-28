module
public import Painting

@[expose] public section
namespace Independent
open Finset
variable {α ι : Type} [Fintype α] [Fintype ι]

open scoped Classical in
noncomputable def debit (v : α → ℕ) (s : Finset α) (x : α) :=
  v x - (if x ∈ s then 1 else 0)

def game (M : ι → Matroid α) : ℕ → (α → ℕ) → (α → ℕ) → Prop
  | 0, need, _ => ∀ x, need x = 0
  | n+1, need, tokens =>
    (∀ x, tokens x = 0 → need x = 0) ∧
    ∀ A : Finset α, A.Nonempty → (∀ x ∈ A, need x ≠ 0) →
      ∃ C ⊆ A, (∀ i, (M i).Indep (↑C : Set α)) ∧
        game M n (debit need C) (debit tokens A)

omit [Fintype α] [Fintype ι] in
theorem accounting (v : α → ℕ) (s : Finset α) : debit v s = Paint.spend v ↑s := by
  classical
  funext x
  by_cases hx : x ∈ s <;> simp [debit,Paint.spend,hx]

omit [Fintype ι] in
theorem full {M : ι → Matroid α} {need tokens : α → ℕ} (win : Paint.Win M need tokens)
    (n : ℕ) (clock : ∑ x, tokens x ≤ n) : game M n need tokens := by
  classical
  induction n generalizing need tokens with
  | zero =>
    cases win with
    | play _ _ safe _ _ _ =>
      rw [game]
      intro x
      have lo : tokens x ≤ ∑ z, tokens z :=
        single_le_sum (f := tokens) (fun y _ => Nat.zero_le _) (mem_univ x)
      have := safe x
      omega
  | succ n ih =>
    cases win with
    | play _ _ safe reply legal cont =>
      rw [game]
      refine ⟨fun x hx => by have := safe x; omega,?_⟩
      intro A ha active
      have moved := cont (↑A) (by simpa using ha) (fun x hx => Nat.pos_of_ne_zero (active x hx))
      refine ⟨(reply ↑A).toFinset,fun x hx => (legal ↑A).1 (Set.mem_toFinset.mp hx),?_,?_⟩
      · rw [Set.coe_toFinset]
        exact (legal ↑A).2
      rw [accounting,accounting,Set.coe_toFinset]
      apply ih moved
      have lt : (∑ x, Paint.spend tokens (↑A) x) < ∑ x, tokens x := by
        apply sum_lt_sum
        · intro x _
          simp only [Paint.spend]
          split <;> omega
        obtain ⟨x,hx⟩ := ha
        refine ⟨x,mem_univ _,?_⟩
        have := safe x (Nat.pos_of_ne_zero (active x hx))
        simp [Paint.spend,hx]
        omega
      omega

noncomputable def multiplicity {q : ℕ} (I : Fin q → Set α) (x : α) : ℕ :=
  Nat.card {j // x ∈ I j}

omit [Fintype α] [Fintype ι] in
theorem convert {q : ℕ} (M : Matroid α) (I : Fin q → Set α) (h : ∀ j, M.Indep (I j)) :
    ∃ p, Paint.Plan M q (multiplicity I) (fun _ => ∅) p := by
  classical
  let s := fun x => univ.filter (fun j => x ∈ I j)
  let p := fun x => (s x).image Fin.val
  have mem (x : α) (j : ℕ) : j ∈ p x ↔ ∃ t : Fin q, x ∈ I t ∧ t.val = j := by
    simp [p,s]
  refine ⟨p,fun _ => empty_subset _,?_,?_,?_⟩
  · intro x
    rw [show p x = _ from rfl,card_image_of_injective _ Fin.val_injective]
    simp [s,multiplicity,Nat.card_eq_fintype_card,Fintype.card_subtype]
  · intro x j hj
    obtain ⟨t,_,rfl⟩ := (mem x j).mp hj
    exact t.isLt
  intro j
  by_cases hj : j < q
  · apply (h ⟨j,hj⟩).subset
    intro x hx
    obtain ⟨t,ht,eq⟩ := (mem x j).mp hx
    rwa [← (show t = ⟨j,hj⟩ from Fin.ext eq)]
  apply M.empty_indep.subset
  intro x hx
  obtain ⟨t,_,rfl⟩ := (mem x j).mp hx
  exact (hj t.isLt).elim

theorem weighted (M : ι → Matroid α) (q : ι → ℕ) (w : α → ℕ)
    (I : ∀ i, Fin (q i) → Set α)
    (good : ∀ i j, (M i).Indep (I i j))
    (enough : ∀ i x, w x ≤ multiplicity (I i) x) :
    let tokens := fun x => w x + ∑ i, (q i - multiplicity (I i) x)
    game M (∑ x, tokens x) w tokens :=
  full (Paint.painting M q (fun i => multiplicity (I i)) w enough
    (fun i => convert _ _ (good i))) _ le_rfl

theorem online (M : ι → Matroid α) (q : ι → ℕ)
    (single : ∀ i, ∃ c : α → Fin (q i), ∀ j, (M i).Indep (c ⁻¹' {j})) :
    let B := 1 + ∑ i, (q i - 1)
    game M (Fintype.card α * B) (fun _ => 1) (fun _ => B) := by
  classical
  choose c hc using single
  let I := fun i j => c i ⁻¹' ({j} : Set (Fin (q i)))
  have one (i : ι) (x : α) : multiplicity (I i) x = 1 := by
    simp [multiplicity,I,Nat.card_eq_fintype_card]
  have h := weighted M q (fun _ => 1) I hc (fun i x => (one i x).ge)
  simpa [one] using h

end Independent
