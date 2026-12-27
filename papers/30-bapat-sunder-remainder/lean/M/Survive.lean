module
public import M.Array
public import M.Sieve
public import M.Load

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum
variable {n l : ℕ}

def survives (x : State n l) := ∀ t, character t x = 1
open scoped Classical

def sift (F : State n l → ℂ) (x : State n l) := if survives x then F x else 0

theorem sifted (F : State n l → ℂ)
    (hf : ∀ t x, F (x ∘ turn n t) = character t x * F x) :
    project id F = project id (sift F) := by
  refine (sieve F character (turn n) char_turn hf univ).trans ?_
  congr 1
  funext x
  by_cases e : survives x
  · simp [sift,e,show ∀ t, character t x = 1 from e]
  · simp [sift,e,show ¬∀ t, character t x = 1 from e]

theorem survives_layer {x : State n l} (g : survives x) (s : Rings l) :
    count (layer x s) 1 + count (layer x s) 2 = 0 ∨
    s.val ≤ 2*count (layer x s) 1 + count (layer x s) 2 := by
  by_contra! hn
  exact (root_ok (bounds s).1).pow_ne_one_of_pos_of_lt (by omega) hn.2 (g (some s))

theorem rim_clean {x : State n l} (hx : word (array n l) x ≠ 0) :
    count (rim x) 2 = 0 := by
  have f : ∀ i, rim x i ≠ 2 := by
    intro i hi
    apply hx
    unfold word
    apply prod_eq_zero (mem_univ (inl i))
    change row _ 0 (rim x i) = 0
    rw [hi]
    simp [row]
  simp [count,f]

theorem rim_pure (h : Scale n l) {x : State n l} (g : survives x)
    (hx : word (array n l) x ≠ 0) :
    rim x = (fun _ => 0) ∨ rim x = (fun _ => 1) := by
  have ht := count_fin (rim x)
  have hc := rim_clean hx
  have hm : 1 ≤ n-tri l := by have := h.room; omega
  by_cases e : count (rim x) 1 = 0
  · exact Or.inl (count_all _ _ (by rw [Fintype.card_fin]; omega))
  · have ge := not_lt.mp (fun lt =>
      (root_ok hm).pow_ne_one_of_pos_of_lt e lt (g none))
    exact Or.inr (count_all _ _ (by rw [Fintype.card_fin]; omega))

theorem big_letter (x : State n l) (d : D) (he : rim x = fun _ => d) :
    n-tri l ≤ count x d := by
  rw [count_split,he,count_const,ite_eq_left rfl,Fintype.card_fin]
  omega

theorem disjoint (h : Scale n l) (x : State n l)
    (h1 : n-tri l ≤ count x 1) : ¬n-tri l ≤ count x 0 := by
  have a := count_total x
  rw [card_array h] at a
  have := h.room
  omega

theorem full_support (h : Scale n l) (y : State n l)
    (a : ¬n-tri l ≤ count y 0) (b : ¬n-tri l ≤ count y 1) :
    project id (word (array n l)) y = 0 := by
  rw [sifted _ word_turn]
  refine sum_eq_zero fun σ _ => ?_
  change sift _ (y ∘ σ) = 0
  unfold sift
  split
  next g =>
    by_contra hn
    rcases rim_pure h g hn with h0|h1
    · exact a ((count_comp y σ 0) ▸ big_letter (y ∘ σ) 0 h0)
    · exact b ((count_comp y σ 1) ▸ big_letter (y ∘ σ) 1 h1)
  rfl

def loss (x : State n l) : ℝ :=
  ∑ s : Rings l, ((count (layer x s) 1 + count (layer x s) 2 : ℕ) : ℝ) *
    height n l s.val ^2 / n

def missed (x : State n l) := (loss x:ℂ) * word (array n l) x

theorem missed_turn (t : Option (Rings l)) (x : State n l) :
    missed (x ∘ turn n t) = character t x * missed x := by
  simp only [missed,word_turn,loss,layer_turn,count_comp]
  ring

def errorPart (x : State n l) :=
  if rim x = (fun _ => 0) then sift missed x else 0

theorem error_support (h : Scale n l) (y : State n l) (a : n-tri l ≤ count y 0) :
    project id missed y = project id errorPart y := by
  rw [sifted _ missed_turn]
  refine sum_congr rfl fun σ _ => ?_
  change sift missed (y ∘ σ) = errorPart (y ∘ σ)
  unfold errorPart
  split
  · rfl
  next hn =>
    unfold sift
    split
    next g =>
      have e : word (array n l) (y ∘ σ) = 0 := by
        by_contra he
        have u := (rim_pure h g he).resolve_left hn
        have z := big_letter (y ∘ σ) 1 u
        rw [count_comp] at z
        exact disjoint h y z a
      rw [missed,e,mul_zero]
    rfl

end Remainder
