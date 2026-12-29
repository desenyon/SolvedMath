module
public import P.Ratio

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {D : Data} {B : ℝ}
  {w : Fin (n+2) → ℝ}

theorem single_merge (h : ∀ i, 1 ≤ w i) (e : Perm (Fin (n+2))) :
    singles (reduceWt e w) = singles w - (ind (w (e 0)=1)+ind (w (e (Fin.succ 0))=1)) := by
  have a : w (e 0)+w (e (Fin.succ 0)) ≠ 1 := by linarith [h (e 0),h (e (Fin.succ 0))]
  simpa only [singles,no a,sub_zero] using reduce_sum w e (fun x => ind (x=1))

theorem risk_merge (r : Ready D) (z : Interior D w) (bp : 0 ≤ B)
    (e : Perm (Fin (n+2))) :
    risk D B (reduceWt e w) ≤ risk D B w + 64*B*D.leak (size (Fin (n+2))) +
      shift (fluct D B w) (e 0) (e (Fin.succ 0)) := by
  let T := ind (w (e 0)=1)+ind (w (e (Fin.succ 0))=1)
  have g : T ≤ 2 := by
    unfold T;linarith only [ind_le_one (w (e 0)=1),ind_le_one (w (e (Fin.succ 0))=1)]
  have y := ratio_move (show 100 ≤ size (Fin (n+2)) by linarith [z.room.floor r])
    r.Np.le (singles_pos w) (singles_max w) (add_nonneg (ind_nonneg _) (ind_nonneg _)) g
  let a := ratioJ D w
  let b := ratioJ D (reduceWt e w)
  have j : b = D.N*(singles w-T)/(size (Fin (n+2))-1)^2 := by
    unfold b ratioJ
    rw [size_next,single_merge z.lower]
  have t : (b-a)^2 ≤ 64*D.leak (size (Fin (n+2))) := by
    rw [j]
    exact y.2.trans (mul_le_mul_of_nonneg_left (ratio_noise r z.room) (by norm_num))
  have v : 0 ≤ surplus a := le_max_left _ _
  have p := mul_le_mul_of_nonneg_left y.1 v
  change surplus a * (D.N*(singles w-T)/(size (Fin (n+2))-1)^2-a) ≤ _ at p
  rw [← j] at p
  unfold risk
  rw [shift,ite_eq_right (e.injective.ne (Fin.succ_ne_zero _).symm)]
  unfold fluct
  change B*(surplus b)^2 ≤ B*(surplus a)^2 + _ + _
  unfold a at p t v ⊢
  simp only [div_eq_mul_inv] at p ⊢
  linarith only [mul_le_mul_of_nonneg_left p bp,
    mul_le_mul_of_nonneg_left (surplus_sq (ratioJ D w) b) bp,mul_le_mul_of_nonneg_left t bp]

theorem risk_short {w : Fin n → ℝ} {v : Fin m → ℝ}
    (r : Ready D) (z : Interior D w) (bp : 1 ≤ B) (low : risk D B w ≤ 1)
    (j : singles v ≤ singles w) (e : size (Fin n)-3 ≤ size (Fin m))
    (g : size (Fin m) ≤ size (Fin n)) :
    risk D B v ≤ risk D B w + 60*B/size (Fin n) := by
  obtain ⟨s,u⟩ := risk_small bp low
  let x := size (Fin n)
  have h : 100 ≤ x := by unfold x;linarith [z.room.floor r]
  have y : ratioJ D v ≤ ratioJ D w + 20/x := ratio_shrink h e g r.Np.le j u
  have t : 0 ≤ surplus (ratioJ D w) := le_max_left _ _
  have a : 20/x ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < x)];linarith
  have p : 0 ≤ 20/x := div_nonneg (by norm_num) (by linarith)
  have c : surplus (ratioJ D v) ≤ surplus (ratioJ D w)+20/x := by
    apply max_le (add_nonneg t p)
    linarith only [y,show ratioJ D w-1 ≤ surplus (ratioJ D w) from le_max_right _ _]
  have q : (surplus (ratioJ D v))^2 ≤ (surplus (ratioJ D w))^2 + 3*(20/x) := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ surplus (ratioJ D v) from le_max_left _ _) c 2,
      mul_le_mul_of_nonneg_right s p,mul_le_mul_of_nonneg_right a p]
  have d := mul_le_mul_of_nonneg_left q (zero_le_one.trans bp)
  unfold x at d
  unfold risk
  simp only [div_eq_mul_inv] at d ⊢
  linarith only [d]
