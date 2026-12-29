module
public import P.First

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m k : ℕ} {F : Type} [Field F] [Fintype F] {D : Data}
  {p : ℝ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem flat_decay (h : ∀ i, Good p (w i) (d i)) (l : 0 < rate p) :
    ∀ i, DecayLaw (rate p) 1 (forget (d i)) := by
  intro i χ
  apply ((h i).decay χ).trans
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
    (h i).low l.le)) (loss_nn _ _)

theorem marked_test (d : Fin n → Dist (Cell F)) (A : Arr (Cell F) n m)
    (k : ℕ) (z : F) :
    |avg (joint d) (fun y => ind (full A)*score k z (add y A))| ≤
      ind (cover A) * |pr (joint (fun i => forget (d i)))
        (fun y => target (add y (value A)) z) - rho F k| + pr (joint d) empty := by
  let g (y : V (Cell F) n) :=
    ind (target (add (fun i => (y i).1) (value A)) z) - rho F k
  have t : avg (joint d) g = pr (joint (fun i => forget (d i)))
      (fun y => target (add y (value A)) z) - rho F k := by
    unfold g
    rw [avg_sub,avg_const,push_joint_avg d (fun _ => Prod.fst)
      (fun y => ind (target (add y (value A)) z))]
    rfl
  have b (y : V (Cell F) n) :
      |ind (full A)*score k z (add y A) - ind (cover A)*g y| ≤ ind (empty y) := by
    by_cases s : full A
    · have q := full_extend A y s
      by_cases u : empty y
      · have v : ¬ cover (add y A) := fun e => (live_add _ _ |>.mp e.1).1 u
        rw [score,no v,zero_mul,mul_zero,zero_sub,abs_neg,abs_mul,
          abs_of_nonneg (ind_nonneg _),yes u]
        exact (mul_le_of_le_one_left (abs_nonneg (g y)) (ind_le_one _)).trans (dev_le _ _ _)
      simp [score,cover,live_add,u,s,q,g,val_add,ind]
    simp [score,s,cover,ind_nonneg]
  rw [← t,← abs_of_nonneg (ind_nonneg (cover A)),← abs_mul,← avg_mul,← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← avg_sub]
  exact (avg_abs _ _).trans (avg_le _ b)

variable [NeZero n]

def noise (D : Data) (n : ℝ) := exp (1-D.l*n)

theorem flat_layer (r : Ready D) (h : Room D (size (Fin n))) :
    Layer (D.l*size (Fin n)) D.l (fun _ : Fin n => (1:ℝ)) (flat _) (D.mist (size (Fin n)))
      (noise D (size (Fin n))) := by
  refine ⟨r.lp, fun _ => le_rfl,?_,by linarith [h.lower r],rfl,rfl,?_⟩
  · intro i
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,flat]
    exact mul_one_div_cancel (size_pos _).ne'
  rw [noise,exp_le_exp]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ]
  exact sub_le_sub_right (div_le_self zero_le_one (by linarith [h.lower r])) _
