module
public import N.Lines

@[expose] public section
noncomputable section
namespace Lines
open Set Module
open scoped Classical

theorem classes {E : Type} [Fintype E] [Nonempty E] (M : Matroid E) (m : ℕ)
    (bound : ∀ R, Covers M R → m * Fintype.card E ≤ R.ncard)
    (A : Type) (f : E → A) (h : ∀ X, InjOn f X → M.Indep X) :
    ∃ x, m ≤ ({y | f y = f x} : Set E).ncard := by
  let R := {z : E × E | f z.2 = f z.1}
  have t : Covers M R := by
    intro C c
    by_contra! p
    apply c.dep.not_indep
    apply h
    intro x hx y hy g
    by_contra ne
    exact p x hx y hy ne g.symm
  let u : R → Σ x, {y // f y = f x} := fun z => ⟨z.val.1,z.val.2,z.property⟩
  have i : Function.Injective u := by
    intro x y e
    exact Subtype.ext (congrArg (fun z : Σ x, {y // f y = f x} => (z.1,z.2.val)) e)
  have g := Fintype.card_le_of_injective u i
  rw [Fintype.card_sigma] at g
  have a := bound R t
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at a
  by_contra! b
  have v := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := E))
    (f := fun x => Fintype.card {y // f y = f x}) (g := fun _ => m)
    (fun x _ => by
      have z := b x
      rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at z
      exact z)
  have w := (a.trans g).trans_lt v
  simp [mul_comm] at w

theorem binom (a s : ℕ) : s * a^s ≤ (a+1)*(a+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := Nat.mul_le_mul_right a ih
    have g := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ a) s) (Nat.le_succ a)
    rw [pow_succ,pow_succ]
    nlinarith

theorem room {a b s : ℕ} (p : 0 < b) (h : 2*a*b ≤ s) :
    2 * (a * (b-1)^s) ≤ b^s := by
  have t := binom (b-1) s
  rw [Nat.sub_add_cancel p] at t
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = 2*a*b * (b-1)^s := by ring
    _ ≤ s * (b-1)^s := Nat.mul_le_mul_right _ h
    _ ≤ _ := t

def start (d : ℕ) := 2*(d+1)^(d+1)*(radix d)^(d+1)

theorem cost_half {d s : ℕ} {K : Type} [Field K] [CharP K 2] [Fintype K]
    (q : Fintype.card K = radix d ^ s) (h : start d ≤ s) :
    2 * finrank K (space d K) ≤ Fintype.card (Pt d K) := by
  apply (Nat.mul_le_mul_left 2 (cost q)).trans
  simp only [Pt,Axis,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,q]
  rw [pow_right_comm (radix d) s (d+1)]
  exact room (by unfold radix; positivity) h

abbrev FieldAt (d s : ℕ) := GaloisField 2 ((d+2)*s)

theorem count_field {d s : ℕ} [Fintype (FieldAt d s)] (h : start d ≤ s) :
    Fintype.card (FieldAt d s) = radix d ^ s := by
  have z : 0 < s := lt_of_lt_of_le (by unfold start radix; positivity) h
  rw [←Nat.card_eq_fintype_card,radix,←pow_mul]
  exact GaloisField.card 2 _ (by positivity)

theorem grow {d : ℕ} (s : ℕ) (h : 2 ≤ d) : s < (radix d ^ s)^(d-1) := by
  calc
    s < 2^s := Nat.lt_two_pow_self
    _ ≤ radix d ^ s := Nat.pow_le_pow_left ((show 2 ≤ d+1 by omega).trans (gap d).le) _
    _ ≤ _ := Nat.le_self_pow (by omega) _
