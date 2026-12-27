module
public import M.Cosets
public import M.Middle

@[expose] public section
noncomputable section
namespace Bases
open Sum Equiv Modulus Finset
open scoped ComplexConjugate
variable {D J : Type} [DecidableEq J]

def put (a : Bool) (x : Unit ⊕ J → D) (d : D) : Bool ⊕ J → D
  | inl b => if b = a then x (inl ()) else d
  | inr j => x (inr j)

omit [DecidableEq J] in
def pack (a : Bool) : ((Unit ⊕ J → D) × D) ≃ (Bool ⊕ J → D) where
  toFun p := put a p.1 p.2
  invFun y := (Sum.elim (fun _ => y (inl a)) (fun j => y (inr j)),y (inl (!a)))
  left_inv := by
    rintro ⟨x,d⟩
    apply Prod.ext
    · funext i
      cases i <;> simp [put]
    · cases a <;> rfl
  right_inv := by
    intro y
    funext i
    rcases i with b|j
    · cases a <;> cases b <;> rfl
    rfl

theorem put_swap (a : Bool) (j : J) (x : Unit ⊕ J → D) (d : D) :
    put a x d ∘ step (some (a,j)) = put a (x ∘ step (some ((),j))) d := by
  funext i
  rcases i with b|k
  · by_cases h : b = a
    · subst b; simp [step,put]
    simp [step,swap_apply_def,put,h]
  by_cases h : k = j
  · subst k; simp [step,put]
  simp [step,swap_apply_def,put,h]

def two (x y : D → ℂ) (a : Bool) := if a then y else x
def one (z : D → ℂ) (_ : Unit) := z

theorem project_two (x y : D → ℂ) (t : Bool → D) :
    project id (word (two x y)) t = pairFun x y (t false) (t true) := by
  have hne : (1 : Perm Bool) ≠ swap false true := by
    intro e; have := Equiv.congr_fun e false; simp at this
  have hu : (univ : Finset (Perm Bool)) = {1,swap false true} := by
    symm
    apply eq_univ_of_card
    simp [hne,Fintype.card_perm]
  simp [project,hu,hne,word,two,pairFun]
  ring

variable [Fintype J]

theorem project_put (a : Bool) (x y : D → ℂ) (G : (J → D) → ℂ) (t : Unit ⊕ J → D) (d : D) :
    project blocks (separate (word (two x y)) G) (put a t d) =
      pairFun x y (t (inl ())) d * project id G (t ∘ inr) := by
  rw [factor_project,separate,project_two]
  cases a
  · rfl
  change pairFun x y d (t (inl ())) * project id G (t ∘ inr) = _
  unfold pairFun
  ring

theorem project_single (z : D → ℂ) (G : (J → D) → ℂ) (t : Unit ⊕ J → D) :
    project blocks (separate (word (one z)) G) t =
      z (t (inl ())) * project id G (t ∘ inr) := by
  rw [factor_project,separate]
  congr 1
  simp [project,word,one]

end Bases
