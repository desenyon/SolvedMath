module
public import E.Thin

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable {n m A U a v : ℝ}

theorem thin_mono (hn : 100 ≤ n) (hm : n-3 ≤ m) (mm : m ≤ n)
    (p : 0 ≤ U) (hu : v ≤ U) (ha : a^2 ≤ A^2) :
    thin m a v ≤ (1+20/n)*thin n A U := by
  have h : 0 < m := by linarith
  have np : 0 < n := by linarith
  have t : n^4 ≤ (n+20)*(n-3)^3 := by
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n),hn,sq_nonneg n]
  have g : n^4 ≤ (n+20)*m^3 := t.trans (by gcongr; linarith)
  have b : m*v+a^2 ≤ n*U+A^2 := add_le_add ((mul_le_mul_of_nonneg_left hu h.le).trans (mul_le_mul_of_nonneg_right mm p)) ha
  rw [thin,thin]
  apply le_trans (div_le_div_of_nonneg_right b (by positivity : 0 ≤ m^3))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ n*U+A^2 by positivity)]

variable {I : Type} [Fintype I] {w : I → ℝ}

theorem mom_nn (w : I → ℝ) (k : ℕ) : 0 ≤ mom w (2*k) :=
  sum_nonneg fun _ _ => by rw [pow_mul];positivity

theorem light_nn (w : I → ℝ) (n : ℝ) (p : 0 ≤ n) :
    0 ≤ thin n (mom w 2) (mom w 4) := by
  have g : 0 ≤ mom w 4 := mom_nn w 2
  unfold thin
  positivity

theorem square_loss (h : ∀ i, 1 ≤ w i) (i j : I) :
    (mom w 2 - lossMom w 2 i j)^2 ≤ (mom w 2)^2 := by
  have g (k : I) : (1/w k)^2 ≤ mom w 2 :=
    single_le_sum (f:=fun z => (1/w z)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have l := loss_mom_nn h 2 i j
  have u : lossMom w 2 i j ≤ 2*mom w 2 := by
    rw [lossMom]
    split
    · linarith only [g i,sq_nonneg (1/w i)]
    linarith only [g i,g j,sq_nonneg (1/(w i+w j))]
  nlinarith

theorem crude_avg (h : ∀ i, 1 ≤ w i) (l : 100 ≤ size I) (p : Dist I) :
    blend p (mergedLight w) ≤ (1+20/size I)*thin (size I) (mom w 2) (mom w 4) := by
  apply avg_bound
  intro i
  apply avg_bound
  intro j
  exact thin_mono l (by linarith) (by linarith) (mom_nn w 2)
    (sub_le_self _ (loss_mom_nn h 4 i j)) (square_loss h i j)

theorem thin_drop {n : ℕ} (w : Fin (n+3) → ℝ) (e : Equiv.Perm (Fin (n+3)))
    (l : 100 ≤ (n:ℝ)+3) :
    thin n (mom (dropWt e w) 2) (mom (dropWt e w) 4) ≤
      (1+20/((n:ℝ)+3))*thin ((n:ℝ)+3) (mom w 2) (mom w 4) := by
  apply thin_mono l (by linarith) (by linarith) (mom_nn w 2)
  · exact drop_mono w e (fun z => (1/z)^4) (fun z => by positivity)
  exact pow_le_pow_left₀ (mom_nn _ 1)
    (drop_mono w e (fun z => (1/z)^2) (fun z => by positivity)) 2
