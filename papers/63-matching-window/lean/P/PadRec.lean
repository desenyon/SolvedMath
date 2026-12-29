module
public import P.Pad

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [Fintype F] {p : ℝ}
  {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem count_one (a : 0 ≤ p) (b : p ≤ 1) (c : p ≤ 1/2)
    (h : ∀ i, Good p (add 1 w i) (add (seed F a b) d i))
    (i : Fin (n+1)) (m j : ℕ) :
    ind (add 1 w i=1)*((1-p)^m*slicePr d m j) ≤
    avg (table (add (seed F a b) d) m) (fun A =>
      ind (empty (tr A i))*ind (category (j+1) A)) := by
  by_cases t : add 1 w i = 1
  swap
  · rw [no t,zero_mul]
    exact avg_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [yes t,one_mul]
  have q := alone_avg i (add (seed F a b) d) (m:=m) (fun B => ind (category j B))
  rw [solo,(h i).none,t,blank_one (by linarith),cut_same _ _ i ((h i).original t a b)] at q
  unfold slicePr pr
  rw [← q]
  apply avg_support
  intro A z
  by_cases x : empty (tr A i)
  · exact mul_le_mul_of_nonneg_left
      (ind_mono (category_up i j x (marked_zero h A i z x))) (ind_nonneg _)
  rw [no x,zero_mul,zero_mul]

theorem count_next (a : 0 ≤ p) (b : p ≤ 1) (c : p ≤ 1/2)
    (h : ∀ i, Good p (w i) (d i)) (m j : ℕ) :
    singles w*(1-p)^m * slicePr (pad (seed F a b) d j) m j ≤
      ((j:ℝ)+1) * slicePr (pad (seed F a b) d (j+1)) m (j+1) := by
  have y := sum_le_sum (s:=univ) fun i _ =>
    count_one (w:=pad 1 w j) (d:=pad (seed F a b) d j) a b c (pad_good h a b c (j+1)) i m j
  rw [← sum_mul,count_empty,Nat.cast_succ] at y
  change singles (pad 1 w (j+1)) * _ ≤ _ at y
  rw [pad_single] at y
  rw [mul_assoc]
  apply le_trans _ y
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg (by linarith) _) (pr_nonneg _ _))

theorem count_iter (a : 0 ≤ p) (b : p ≤ 1) (c : p ≤ 1/2)
    (h : ∀ i, Good p (w i) (d i)) (m j : ℕ) :
    (singles w*(1-p)^m)^j * slicePr d m 0 ≤
      (j.factorial:ℝ) * slicePr (pad (seed F a b) d j) m j := by
  have u : 0 ≤ singles w*(1-p)^m := mul_nonneg (singles_pos _) (pow_nonneg (by linarith) _)
  induction j with
  | zero => simp [pad]
  | succ j ih =>
    rw [pow_succ',mul_assoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left ih u).trans
    linarith only [mul_le_mul_of_nonneg_left (count_next a b c h m j)
      (Nat.cast_nonneg j.factorial : 0 ≤ (j.factorial:ℝ))]
