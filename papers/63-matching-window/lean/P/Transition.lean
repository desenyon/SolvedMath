module
public import P.Paired

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m k : ℕ} [NeZero n] {F : Type} [Field F] [Fintype F] {D : Data}
  {p a : ℝ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

omit [NeZero n] in
theorem size_le (h : ∀ i, Good p (w i) (d i)) : size (Fin n) ≤ total w := by
  simpa [size,total] using sum_le_sum (s:=univ) fun i _ => (h i).low

theorem empty_small (r : Ready D) (h : ∀ i, Good p (w i) (d i))
    (v : 0 ≤ p) (u : p ≤ 1/2) (l : D.l = rate p) :
    pr (joint d) empty ≤ noise D (size (Fin n)) := by
  rw [empty_prob h,noise,blank,exp_le_exp]
  have e : D.l ≤ gap p := by rw [l,rate];nlinarith [(gap_bounds v u).1]
  linarith only [mul_le_mul e (size_le h) (size_pos _).le (r.lp.le.trans e)]

theorem first_step (r : Ready D) (room : Room D (size (Fin n)))
    (h : ∀ i, Good p (w i) (d i)) (v : 0 ≤ p) (u : p ≤ 1/2) (l : D.l = rate p)
    (odd : (2:F) ≠ 0) (g : Arc F D.c) (e : m+(k+1)=n) (low : (k+1:ℝ) ≤ D.K)
    (z : F) (t : k=0 ∨ z=0) :
    |firstTerm d m k z| ≤
      (1-D.Bstep (size (Fin n)) (k+1))*avg (table d m) (collision k) +
      D.Bstep (size (Fin n)) (k+1)*avg (table d m) (score (k+1) 0) +
      2*noise D (size (Fin n)) := by
  let N := size (Fin n)
  let b := D.Bstep N (k+1)
  have y : ∀ i, DecayLaw D.l 1 (forget (d i)) := by
    rw [l];exact flat_decay h (l ▸ r.lp)
  have point (A : Arr (Cell F) n m) :
      |avg (joint d) (fun Y => ind (full A)*score k z (add Y A))| ≤
        (1-b)*collision k A+b*score (k+1) 0 A + 2*noise D N := by
    apply (marked_test d A k z).trans
    have j := signed_early odd (flat_layer r room) _ y (value A) g e
      (room.rate r (by simp : 1 ≤ (k+1:ℝ))) low z t
    have f : score (k+1) 0 A = ind (cover A)*ind (Bad (value A)) := by
      simp [score,rho,target,Bad]
    rw [f,collision]
    unfold b Bstep stayAt N
    linarith only [mul_le_mul_of_nonneg_left j (ind_nonneg (cover A)),
      empty_small r h v u l,mul_le_of_le_one_left (show 0 ≤ noise D (size (Fin n)) from (exp_pos _).le)
        (ind_le_one (cover A))]
  refine (avg_abs _ _).trans ((avg_le (table d m) point).trans ?_)
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const]
