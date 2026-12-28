module
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

abbrev Powers (d : ℕ) := Fin d → ℕ

def digits (d p : ℕ) : Finset (Fin d → Fin p) :=
  univ.filter fun u => ∃ i, (u i).val ≠ 0

def bad (d p : ℕ) : ℕ → Finset (Powers d)
  | 0 => {0}
  | h+1 => ((digits d p) ×ˢ bad d p h).image
    (fun z i => (z.1 i).val + p * z.2 i)

theorem digit_count (d p : ℕ) (v : 0 < p) : (digits d p).card = p^d - 1 := by
  let e : Fin d → Fin p := fun _ => ⟨0,v⟩
  have w : digits d p = univ.erase e := by
    ext u
    simp only [digits,mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · rintro ⟨i,z⟩ rfl
      exact z rfl
    intro t
    by_contra! y
    exact t (funext fun i => Fin.ext (y i))
  rw [w,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem bad_count (d p h : ℕ) (v : 0 < p) :
    (bad d p h).card ≤ (p^d-1)^h := by
  induction h with
  | zero => simp [bad]
  | succ h ih =>
    rw [bad,pow_succ']
    apply card_image_le.trans
    rw [card_product,digit_count d p v]
    exact Nat.mul_le_mul_left _ ih

def Blank {d : ℕ} (p h : ℕ) (e : Powers d) : Prop :=
  ∃ i j : ℕ, i+j+1=h ∧ ∃ a b : Powers d, ∀ k,
    a k < p^i ∧ b k < p^j ∧ e k = a k + p^(i+1) * b k

theorem split {p d : ℕ} (v : 0 < p) (h : ℕ) (e : Powers d) (l : ∀ i, e i < p^h) :
    e ∈ bad d p h ∨ Blank p h e := by
  induction h generalizing e with
  | zero =>
    left
    have a : e = 0 := by ext i; have := l i; simp; simp at this; exact this
    simp [bad,a]
  | succ h ih =>
    let b : Powers d := fun i => e i / p
    have t (i) : b i < p^h := (Nat.div_lt_iff_lt_mul v).mpr (by rw [← pow_succ];exact l i)
    let u : Fin d → Fin p := fun i => ⟨e i % p,Nat.mod_lt _ v⟩
    have r (i) : e i = (u i).val + p * b i := (Nat.mod_add_div _ _).symm
    by_cases g : ∃ i, (u i).val ≠ 0
    · rcases ih b t with z|⟨i,j,w,a,c,y⟩
      · left
        rw [bad]
        exact mem_image.mpr ⟨(u,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,g⟩,z⟩,
          funext fun k => (r k).symm⟩
      right
      refine ⟨i+1,j,by omega,(fun k => (u k).val + p*a k),c,fun k => ?_⟩
      obtain ⟨f,o,m⟩ := y k
      refine ⟨?_,o,?_⟩
      · rw [pow_succ']
        have s := Nat.mul_le_mul_left p (show a k + 1 ≤ p^i from f)
        rw [Nat.mul_succ] at s
        have := (u k).isLt
        dsimp only; omega
      rw [r k,m,pow_succ' p (i+1)]
      ring
    push Not at g
    right
    exact ⟨0,h,by omega,0,b,fun k => ⟨by simp,t k,by rw [r k,g k];simp⟩⟩
