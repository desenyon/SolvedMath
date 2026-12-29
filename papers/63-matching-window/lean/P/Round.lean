module
public import P.Price

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {D : Data} {N κ P p U A : ℝ} {n m k : ℕ} {F : Type} [Field F] [Fintype F]
  {w : Fin (n+2) → ℝ} {d : Fin (n+2) → Dist (Cell F)}

def annual (U P : ℝ) := 5+8*P+tariff U P*exp (2*U)

theorem annual_pos (up : 0 ≤ U) (pp : 0 ≤ P) : 0 ≤ annual U P := by
  unfold annual tariff;positivity

theorem annual_le {t b x : ℝ} (r : Ready D) (up : 0 ≤ U) (pp : 0 ≤ P)
    (j : exp (-2*U) ≤ x) (g : t ≤ tariff U P/D.N) :
    (b+margin D P)*x+t ≤ (b+annual U P/D.N)*x := by
  have a := r.Np
  have o : 0 ≤ tariff U P := by unfold tariff;positivity
  have l := mul_le_mul_of_nonneg_left j (show 0 ≤ tariff U P/D.N*exp (2*U) by positivity)
  rw [neg_mul,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at l
  unfold margin annual
  simp only [div_eq_mul_inv] at l g ⊢
  linarith only [l,g]

theorem quote_low {w : Fin n → ℝ} {s : ℝ} (r : Ready D) (b : total w ≤ N)
    (pp : 1 ≤ P) (kp : 0 ≤ κ) (a : 0 ≤ A) (small : quoteAt D N κ P w s A ≤ 1) :
    κ*D.wall (size (Fin n)) s ≤ 1 ∧ D.squareFee w ≤ 1 := by
  have f := bank_nn r b (show 0 ≤ P by linarith)
  have t := mul_nonneg kp (wall_pos D (size (Fin n)) s).le
  have j := mul_nonneg r.lp.le (sub_nonneg.mpr b)
  have y := le_mul_of_one_le_left (add_nonneg (square_nn r w) j) pp
  unfold quoteAt at small
  unfold bank at f small
  constructor <;> linarith

theorem round_step (r : Ready D) (room : Room D (size (Fin (n+2))))
    (h : ∀ i, Good p (w i) (d i)) (v : 0 ≤ p) (u : p ≤ 1/2) (l : D.l = rate p)
    (odd : (2:F) ≠ 0) (g : Arc F D.c) (e : m+(k+1)=n+2) (low : (k+1:ℝ) ≤ D.K)
    (y : D.N/2 ≤ size (Fin (n+2))) (mass : total w ≤ N) (hi : N ≤ D.N)
    (up : 0 ≤ U) (uc : 2*U ≤ D.N) (pp : 1 ≤ P) (kp : 0 ≤ κ) (a : 0 ≤ A)
    (u1 : (1-p)^m ≤ U/D.N) (u2 : noise D (size (Fin (n+2))) ≤ U/D.N)
    (pair : ∀ e : Perm (Fin (n+2)), Early (fuseLaw e d) m k
      (quoteAt D N κ P (reduceWt e w) (k+1) A))
    (more : Early d m (k+1) (quoteAt D N κ P w (k+1+1) A))
    (cutRow : ∀ i, Early (cut i d) m k (quoteAt D N κ P (cut i w) (k+1) A)) :
    Early d (m+1) k (quoteAt D N κ P w (k+1) A + annual U P/D.N) := by
  have pq : 0 ≤ P := by linarith
  have q := r.Np
  have j := r.Lp
  have an := div_nonneg (annual_pos up pq) q.le
  by_cases small : quoteAt D N κ P w (k+1) A ≤ 1
  case neg => exact early_unit _ (by linarith)
  obtain ⟨t,f⟩ := quote_low r mass pp kp a small
  have o := (size_pos _).le.trans (size_le h)
  have b := mass.trans hi
  have sp : 1 ≤ (k+1:ℝ) := by simp
  have mm : 0 ≤ margin D P := by unfold margin;positivity
  have ec : 0 ≤ extra D P := by unfold extra;positivity
  intro z hz
  have ii := avg_price (N:=N) (A:=A) r room sp pq kp y o b t
  have work := first_cost r room h v u l odd g e low z hz _ (left_pos r mass pq kp a)
    (fun j => by rw [← left_eq];exact pair j) more ii
  have z1 := account h v u (by omega) z hz work
    (fun i => (cutRow i).enlarge (by linarith only [cut_price (N:=N) (A:=A) r room sp pq kp f t i,mm]))
    (add_nonneg (price_nn r mass pq kp a) mm) ec
  exact z1.trans (annual_le r up pq (full_min r room.high v u up uc u1 h)
    (toll_le r v u l room.high y o b up pq u1 u2))
