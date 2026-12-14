import Stars.Average

/-! Lemma 3. Compare two copies and the double cover by conditioning
on their pointwise disagreement. Odd Fourier characters cancel by a flip. -/
noncomputable section
namespace Stars
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

def wt (x y : Bool) := 1 - sgn x * sgn y / 3

lemma wt_pos (x y : Bool) : 0 < wt x y := by cases x <;> cases y <;> norm_num [wt,sgn]
lemma wt_symm (x y : Bool) : wt x y = wt y x := by simp [wt,mul_comm]

def Z (s : Finset E) (a b : E → V) : ℝ :=
  av fun x : V → Bool => ∏ e ∈ s, wt (x (a e)) (x (b e))

def double (s : Finset E) (a b : E → V) : ℝ :=
  av fun x : V → Bool => av fun y : V → Bool =>
    ∏ e ∈ s, wt (x (a e)) (y (b e)) * wt (x (b e)) (y (a e))

def base (p q x y : Bool) : ℝ :=
  if p && q then 10/9 else wt x y * wt (xor p x) (xor q y)

def chi (p q x y : Bool) : ℝ :=
  if p && q then sgn x * sgn y else 0

lemma base_pos (p q x y : Bool) : 0 ≤ base p q x y := by
  unfold base; split
  · norm_num
  · exact (mul_pos (wt_pos ..) (wt_pos ..)).le

lemma base_invar (p q x y t u : Bool) :
    base p q (xor (p && t) x) (xor (q && u) y) = base p q x y := by
  cases p <;> cases q <;> cases x <;> cases y <;> cases t <;> cases u <;>
    norm_num [base, wt, sgn]

lemma chi_mul (p q x y t u : Bool) :
    chi p q (xor (p && t) x) (xor (q && u) y) = chi p q t u * chi p q x y := by
  cases p <;> cases q <;> cases x <;> cases y <;> cases t <;> cases u <;>
    norm_num [chi, sgn]

lemma same (p q x y : Bool) :
    wt x y * wt (xor p x) (xor q y) =
      (-2/3) * chi p q x y + base p q x y := by
  cases p <;> cases q <;> cases x <;> cases y <;> norm_num [base, wt, sgn, chi]

lemma cross (p q x y : Bool) :
    wt x (xor q y) * wt y (xor p x) =
      (2/3) * chi p q x y + base p q x y := by
  cases p <;> cases q <;> cases x <;> cases y <;> norm_num [base, wt, sgn, chi]

end Stars
