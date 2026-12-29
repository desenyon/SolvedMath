module
public import P.RowCost

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {n m k : ℕ} [NeZero n] {F : Type} [Field F] [Fintype F]
  {l c x W K t f u : ℝ}

theorem raw_early (odd : (2:F) ≠ 0)
    (a : Layer x l (fun _ : Fin n => (1:ℝ)) (flat _) f u)
    (p : Fin n → Dist F) (h : ∀ i, DecayLaw l 1 (p i))
    (A : Arr F n m) (g : Arc F c) (d : m+(k+1)=n)
    (z : Rate l c x (k+1) W K t) (hk : 1 ≤ k) (low : (k+1:ℝ) ≤ K) :
    pr (joint p) (fun y => Bad (add y A)) ≤
      (1-f)*stay l c x (k+1) W*coll (flat _) (feat A) + f*coll (flat _) (feat A) +
      (1-f)*(1-stay l c x (k+1) W)*ind (Bad A) + u := by
  by_cases small : (k+1:ℝ) ≤ 1000
  · rw [stay,ite_eq_left small]
    exact short_cond odd a p h g z.cp d (z.slow small) hk A
  by_cases bad : Bad A
  · rw [bad_coll bad,yes bad]
    linarith only [pr_le (joint p) (fun y => Bad (add y A)),a.nonneg]
  obtain ⟨S,j,hs,hj⟩ := pivot_index odd bad d
  have sizeS : (S.card:ℝ) = (k+1:ℝ) := by simp [hs]
  have sp : 0 < (k+1:ℝ) := by positivity
  have o := z.low low
  have v := z.narrow
  have e := probe_fine a p h (feat A) 0 S (by rw [sizeS];linarith)
  simp only [lin_out,out_bad] at e
  have b := double_estimate (feat A) S j hj (sqrt_pos.mpr sp)
    ((sq_sqrt sp.le).trans sizeS.symm) a.lp (fine_pos z.xp).le
    (show fine x ≤ 1 by linarith [fine_max a.thick])
    (sizeS.symm ▸ o : 2*l*S.card ≤ 1/x^2) (by linarith)
  rw [sizeS] at b
  have q := b.trans (mul_le_mul_of_nonneg_right (z.linear (not_le.mp small) low)
    ((one_div_pos.mpr (size_pos _)).le.trans (coll_floor _)))
  rw [no bad,mul_zero,_root_.add_zero,mul_assoc (1-f)]
  exact e.trans (by gcongr; exact sub_nonneg.mpr a.cap)

theorem signed_early (odd : (2:F) ≠ 0)
    (a : Layer x l (fun _ : Fin n => (1:ℝ)) (flat _) f u)
    (p : Fin n → Dist F) (h : ∀ i, DecayLaw l 1 (p i))
    (A : Arr F n m) (g : Arc F c) (d : m+(k+1)=n)
    (z : Rate l c x (k+1) W K t) (low : (k+1:ℝ) ≤ K)
    (j : F) (r : k=0 ∨ j=0) :
    |pr (joint p) (fun y => target (add y A) j) - rho F k| ≤
      (1-(1-f)*(1-stay l c x (k+1) W))*(coll (flat _) (feat A) - rho F k) +
      (1-f)*(1-stay l c x (k+1) W)*ind (Bad A) + u := by
  rw [show 1-(1-f)*(1-stay l c x (k+1) W) = (1-f)*stay l c x (k+1) W+f by ring,
    add_mul _ f]
  by_cases t : k=0
  · subst k
    simp only [Nat.cast_zero,zero_add] at low z
    simp only [Nat.zero_add] at d
    subst n
    simp only [Nat.cast_zero,zero_add,target_sq,rho,ite_true,stay,ite_eq_left
      (by norm_num : (1:ℝ) ≤ 1000),mul_one]
    exact square_cond a p h j g z.cp (by simpa using z.slow (by norm_num)) A
  have y := r.resolve_left t
  subst j
  rw [rho,ite_eq_right t,sub_zero,sub_zero,abs_of_nonneg (pr_nonneg _ _)]
  exact raw_early odd a p h A g d z (by omega) low
