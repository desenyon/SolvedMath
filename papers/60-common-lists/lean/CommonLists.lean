module
public import N.Palette

@[expose] public section
namespace Paint
variable {ι α β : Type} [Fintype ι] [Fintype α] [LinearOrder β] [DecidableEq ι]

def rounds (n D : ℕ) := cap n D (n * (D+1))

def Success (L : α → Finset β) (M : ι → Matroid α) (g : α → β) :=
  (∀ x, g x ∈ L x) ∧ ∀ i b, (M i).Indep {x | g x = b}

theorem common (d : ι → ℕ) (L : α → Finset β)
    (size : ∀ x, (∑ i, d i) < (L x).card) :
    ∃ (l : α → ℕ → ℕ) (out : State ι α → α → β),
      (∃ r : Policy ι α, Legal l r) ∧
      ∀ r : Policy ι α, Legal l r → ∀ M p, Valid M d p →
        Success L M (out ((nextState r M)^[rounds (Fintype.card α) (∑ i, d i)] p)) := by
  obtain ⟨read,rank,mem,inc,bd⟩ := compress _ L size
  let l := fun x t => rank (read x t)
  let out := fun (p : State ι α) x => read x (level p x)
  refine ⟨l,out,policy l,?_⟩
  intro r hr M p hp
  let t := rounds (Fintype.card α) (∑ i, d i)
  have res := finish hr (d := d) inc (fun x j _ => bd (read x j)) t hp (Nat.le_add_left _ _)
  constructor
  · intro x
    exact mem x _ (limit res.1.1 x)
  intro i b
  apply (res.2 i (rank b)).subset
  intro x hx
  exact congrArg rank (show out ((nextState r M)^[t] p) x = b from hx)

end Paint
