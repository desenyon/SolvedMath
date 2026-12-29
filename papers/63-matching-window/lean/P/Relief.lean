module
public import P.DecayRows

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n : ℕ} {w : Fin n → ℝ} {M : ℝ} {T : Finset (Fin n)}

def relief (G : Stage) (M : ℝ) (w : Fin n → ℝ) (i j : Fin n) :=
  lossRow (cutoff G.D) M w i * (1-ind (i=j))

def selectLoad (G : Stage) (M : ℝ) (w : Fin n → ℝ) (i j : Fin n) :=
  G.discount (size (Fin n)-1)*(excess (cutoff G.D) M w-G.relief M w i j)

def random (T : Finset (Fin n)) [Nonempty T] := focus (fun i : T => i.val)

theorem relief_mean (G : Stage) (M : ℝ) (w : Fin n → ℝ)
    (T : Finset (Fin n)) [Nonempty T] :
    blend (random T) (G.relief M w) =
      avg (random T) (lossRow (cutoff G.D) M w) * (1-1/size T) := by
  have y (i : T) : avg (flat T) (fun j => ind (i.val=j.val)) = 1/size T := by
    simp [avg,flat,ind]
  unfold blend random focus relief
  simp only [push_avg,avg_mul,avg_sub,avg_const,y,avg_rmul]

theorem Sample.gain [Nonempty T] (a : Sample G w T) (r : G.Ok)
    (h : singles w ≤ M) (high : 40 < G.D.l*size (Fin n)) :
    G.D.l/50*excess (cutoff G.D) M w ≤ blend (random T) (G.relief M w) := by
  have pos := size_pos T
  obtain ⟨u,v⟩ := a.promote high
  have e : ∑ i : T, lossRow (cutoff G.D) M w i.val = ∑ i, lossRow (cutoff G.D) M w i :=
    Fintype.sum_of_injective _ Subtype.val_injective _ _ (by
      intro i z
      exact no fun g => z ⟨⟨i,v i g.2⟩,rfl⟩) (fun _ => rfl)
  have q : 2 ≤ size T := by
    apply le_of_mul_le_mul_left _ (mul_pos r.r.Cp r.r.lp)
    apply le_trans _ a.wide
    have b := r.smallC
    have j : 2*G.D.C ≤ G.D.C^3 := by
      have k := pow_le_pow_right₀ r.c (by decide : 2 ≤ 3)
      nlinarith [r.r.big]
    linarith only [b,mul_le_mul_of_nonneg_left j r.r.lp.le]
  have k : 1/2 ≤ 1-1/size T := by
    linarith only [one_div_le_one_div_of_le (by norm_num) q]
  have j : G.D.l/50*excess (cutoff G.D) M w ≤
      (∑ i, lossRow (cutoff G.D) M w i)/size T * (1/2) := by
    have z : 0 ≤ excess (cutoff G.D) M w := le_max_left _ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_right u z,loss_sum h (cutoff G.D),z]
  rw [relief_mean,random,focus,push_avg,flat_sum,e]
  exact j.trans (mul_le_mul_of_nonneg_left k (div_nonneg
    (sum_nonneg fun _ _ => ind_nonneg _) pos.le))

theorem Sample.saving [Nonempty T] (a : Sample G w T) (r : G.Ok)
    (h : singles w ≤ M) :
    blend (random T) (G.selectLoad M w) ≤ G.load M w := by
  have v : 0 ≤ blend (random T) (G.relief M w) := avg_nonneg _ fun i =>
    avg_nonneg _ fun j => mul_nonneg (ind_nonneg _) (sub_nonneg.mpr (ind_le_one _))
  unfold selectLoad blend
  simp only [avg_mul,avg_sub,avg_const]
  unfold load
  by_cases u : 40 < G.D.l*size (Fin n)
  · have e := mul_le_mul_of_nonneg_left (a.gain r h u)
      (r.discount_nn (size (Fin n)-1))
    have j := mul_le_mul_of_nonneg_right (r.discount_le (size (Fin n)) zero_le_one
      (by norm_num : (1:ℝ) ≤ 3)) (show 0 ≤ excess (cutoff G.D) M w from le_max_left _ _)
    have q := mul_le_mul_of_nonneg_right (r.forward (size (Fin n)))
      (show 0 ≤ G.D.l*excess (cutoff G.D) M w from mul_nonneg r.r.lp.le (le_max_left _ _))
    unfold blend at e
    linarith only [e,j,q]
  have t : G.discount (size (Fin n)-1) = G.discount (size (Fin n)) := by
    unfold discount
    rw [max_eq_left (by linarith [r.r.lp] : G.D.l*(size (Fin n)-1)-40 ≤ 0),
      max_eq_left (by linarith : G.D.l*size (Fin n)-40 ≤ 0)]
  rw [t]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ v) (r.discount_nn _)

theorem selectLoad_diag (r : G.Ok) (M : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    G.load M w ≤ G.selectLoad M w i i := by
  rw [selectLoad,relief,yes rfl,sub_self,mul_zero,sub_zero,load]
  exact mul_le_mul_of_nonneg_right (r.forward _) (le_max_left _ _)

theorem selectLoad_merge {w : Fin (n+2) → ℝ} (r : G.Ok)
    (a : Active G w) (j : ℕ) (e : Perm (Fin (n+2))) :
    G.load j (reduceWt e w) ≤ G.selectLoad j w (e 0) (e (Fin.succ 0)) := by
  rw [selectLoad,relief,no (e.injective.ne (Fin.succ_ne_zero _).symm),
    sub_zero,mul_one,load,size_next n]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (loss_gain a.lower j rfl e))
    (r.discount_nn _)
