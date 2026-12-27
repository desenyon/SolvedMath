module
public import M.Spin

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum

variable [Start]

abbrev Body (l : ℕ) := Σ s : Rings l, Fin s.val
abbrev Idx (n l : ℕ) := Fin (n - tri l) ⊕ Body l
abbrev State (n l : ℕ) := Idx n l → D

variable {n l : ℕ}

theorem rings_sum (l : ℕ) : ∑ s : Rings l, s.val = tri l :=
  sum_coe_sort (Icc first l) (fun s => s)

theorem card_array (h : Scale n l) : Fintype.card (Idx n l) = n := by
  simp only [Idx,Body,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,rings_sum]
  have := h.room
  omega

def phase : Idx n l → ℂ
  | inl i => halfRoot (n-tri l) ^ i.val
  | inr ⟨s,j⟩ => root s.val ^ j.val

def level : Idx n l → ℝ
  | inl _ => 0
  | inr ⟨s,_⟩ => height n l s.val

def array (n l : ℕ) (i : Idx n l) := row (phase i) (level i)

theorem phase_unit (i : Idx n l) : ‖phase i‖ = 1 := by
  rcases i with i|⟨s,j⟩
  · exact half_power_norm i
  · exact power_norm j

def rim (x : State n l) (i : Fin (n-tri l)) := x (inl i)
def layer (x : State n l) (s : Rings l) (i : Fin s.val) := x (inr ⟨s,i⟩)

theorem count_split (x : State n l) (d : D) :
    count x d = count (rim x) d + ∑ s, count (layer x s) d := by
  unfold count
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

theorem word_split (x : State n l) :
    word (array n l) x = word (equator (n-tri l)) (rim x) *
      ∏ s : Rings l, word (circle s.val (height n l s.val)) (layer x s) := by
  unfold word
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  rfl

def act {m : ℕ} (b : Prop) [Decidable b] : Perm (Fin m) :=
  if b then (finRotate m).symm else Equiv.refl _

def turn (n : ℕ) (t : Option (Rings l)) : Perm (Idx n l) :=
  sumCongr (act (t = none)) (sigmaCongrRight (fun s : Rings l => act (t = some s)))

def character (t : Option (Rings l)) (x : State n l) : ℂ :=
  match t with
  | none => root (n-tri l) ^ count (rim x) 1
  | some s => root s.val ^ (2 * count (layer x s) 1 + count (layer x s) 2)

theorem rim_turn (t : Option (Rings l)) (x : State n l) :
    rim (x ∘ turn n t) = rim x ∘ act (t = none) := rfl

theorem layer_turn (t : Option (Rings l)) (x : State n l) (s : Rings l) :
    layer (x ∘ turn n t) s = layer x s ∘ act (t = some s) := rfl

theorem char_turn (t u : Option (Rings l)) (x : State n l) :
    character u (x ∘ turn n t) = character u x := by
  cases u <;> simp only [character,rim_turn,layer_turn,count_comp]

theorem word_turn (t : Option (Rings l)) (x : State n l) :
    word (array n l) (x ∘ turn n t) = character t x * word (array n l) x := by
  rw [word_split,word_split x,rim_turn]
  simp only [layer_turn]
  cases t with
  | none =>
    simp only [character,act,reduceCtorEq,↓reduceIte,equator_turn]
    rw [mul_assoc]
    rfl
  | some t =>
    have a (s : Rings l) :
        word (circle s.val (height n l s.val)) (layer x s ∘ act (some t = some s)) =
        (if t = s then character (some t) x else 1) *
          word (circle s.val (height n l s.val)) (layer x s) := by
      by_cases h : t = s
      · subst s
        simp only [act,↓reduceIte,circle_turn,character]
      · simp only [act,Option.some.injEq,h,↓reduceIte,one_mul]; rfl
    simp only [a,prod_mul_distrib,Fintype.prod_ite_eq]
    rw [mul_left_comm]
    rfl

end Remainder
