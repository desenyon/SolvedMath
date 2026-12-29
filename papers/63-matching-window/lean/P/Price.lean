module
public import P.Normalize

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {D : Data} {N κ P s A : ℝ} {n : ℕ}

def quoteAt (D : Data) (N κ P : ℝ) (w : Fin n → ℝ) (s A : ℝ) :=
  κ*D.wall (size (Fin n)) s + bank D N P w + A

def margin (D : Data) (P : ℝ) := (5+8*P)/D.N
def leftPrice (D : Data) (N κ P : ℝ) (w : Fin n → ℝ) (s A : ℝ) (i j : Fin n) :=
  κ*D.wall (size (Fin n)-1) s + bank D N P w + A + fee D P w i j

variable {w : Fin n → ℝ}

theorem bank_nn (r : Ready D) (b : total w ≤ N) (q : 0 ≤ P) :
    0 ≤ bank D N P w := mul_nonneg q
  (add_nonneg (square_nn r _) (mul_nonneg r.lp.le (sub_nonneg.mpr b)))

theorem price_nn (r : Ready D) (b : total w ≤ N) (q : 0 ≤ P) (k : 0 ≤ κ) (a : 0 ≤ A) :
    0 ≤ quoteAt D N κ P w s A :=
  add_nonneg (add_nonneg (mul_nonneg k (wall_pos _ _ _).le) (bank_nn r b q)) a

theorem size_next (n : ℕ) : size (Fin (n+1)) = size (Fin (n+2))-1 := by
  simp [size];ring

theorem left_eq (D : Data) (N κ P : ℝ) (w : Fin (n+2) → ℝ) (s A : ℝ) (e : Perm (Fin (n+2))) :
    quoteAt D N κ P (reduceWt e w) s A =
    leftPrice D N κ P w s A (e (Fin.succ 0)) (e 0) := by
  rw [quoteAt,size_next,bank_pair,leftPrice];ring

theorem left_pos (r : Ready D) (b : total w ≤ N) (q : 0 ≤ P) (k : 0 ≤ κ) (a : 0 ≤ A)
    (i : Fin n) : 0 ≤ leftPrice D N κ P w s A i i := by
  have l := r.lp
  rw [leftPrice,fee,mul_assoc _ (w i)]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg k (wall_pos _ _ _).le)
    (bank_nn r b q)) a) (mul_nonneg (by positivity) (mul_self_nonneg _))

theorem cut_price {w : Fin (n+2) → ℝ} (r : Ready D)
    (room : Room D (size (Fin (n+2)))) (sp : 1 ≤ s)
    (q : 0 ≤ P) (k : 0 ≤ κ) (g : D.squareFee w ≤ 1)
    (h : κ*D.wall (size (Fin (n+2))) s ≤ 1) (i : Fin (n+2)) :
    quoteAt D N κ P (cut i w) s A ≤ quoteAt D N κ P w s A + extra D P := by
  have y : D.l ≤ 1/D.L := (le_div_iff₀ r.Lp).mpr (small_product r)
  rw [quoteAt,quoteAt,size_next,extra]
  have b := bank_cut (N:=N) r g i q
  simp only [div_eq_mul_inv] at b y ⊢
  linarith only [scaled_shift r room sp k h,b,y]

theorem avg_price [NeZero n] (r : Ready D) (room : Room D (size (Fin n))) (sp : 1 ≤ s)
    (q : 0 ≤ P) (k : 0 ≤ κ) (y : D.N/2 ≤ size (Fin n)) (g : 0 ≤ total w)
    (b : total w ≤ D.N) (h : κ*D.wall (size (Fin n)) s ≤ 1) :
    (1-D.Bstep (size (Fin n)) s)*blend (flat _) (leftPrice D N κ P w s A) +
      D.Bstep (size (Fin n)) s*quoteAt D N κ P w (s+1) A ≤
    quoteAt D N κ P w s A + margin D P := by
  have f := fee_mean r w g b y q
  obtain ⟨l,u⟩ := B_range r room sp
  have o := (show 0 ≤ 16/size (Fin n) from div_nonneg (by norm_num) (size_pos _).le).trans l
  have m := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr u)
  have p := mul_nonneg o (div_nonneg (show 0 ≤ 8*P by positivity) r.Np.le)
  have j := leak_tiny r room y
  unfold blend at m ⊢
  unfold leftPrice quoteAt margin
  simp only [avg_add,avg_const]
  simp only [div_eq_mul_inv] at j m p ⊢
  linarith only [m,j,p,scaled_drift r room sp k h]
