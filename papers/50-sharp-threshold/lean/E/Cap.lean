module
public import E.Size

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv Real
open scoped Classical
variable {D : Data} {n : ℕ}

def spill (D : Data) (x y : ℝ) := x+y-min D.B (x+y)

theorem spill_nn (D : Data) (x y : ℝ) : 0 ≤ D.spill x y :=
  sub_nonneg.mpr (min_le_right _ _)

theorem spill_le {x y : ℝ} (r : Ready D) (a : 1 ≤ x) (b : 1 ≤ y)
    (u : x ≤ D.B) (v : y ≤ D.B) : D.spill x y ≤ x*y/D.B := by
  rw [spill,le_div_iff₀ r.Bp]
  rcases min_choice D.B (x+y) with e | e
  · rw [e]
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  rw [e,sub_self,zero_mul]
  exact mul_nonneg (by linarith) (by linarith)

theorem spill_max {x y : ℝ} (r : Ready D) (a : 1 ≤ x) (b : 1 ≤ y)
    (u : x ≤ D.B) (v : y ≤ D.B) : D.spill x y ≤ D.B := by
  apply (spill_le r a b u v).trans
  rw [div_le_iff₀ r.Bp]
  exact mul_le_mul u v (by linarith) r.Bp.le

theorem reduce_total (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) (D : Data) :
    total (reduceWt D.B e w) = total w - D.spill (w (e 0)) (w (e (Fin.succ 0))) := by
  have u := Equiv.sum_comp e w
  rw [total,total,← u,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => w (e i)),
    Fin.sum_univ_succ (fun i => w (e i.succ))]
  simp only [reduceWt,add_zero,add_succ,spill]
  ring

theorem drop_total (w : Fin (n+3) → ℝ) (e : Perm (Fin (n+3))) :
    total (dropWt e w) = total w - w (e 0) - w (e (Fin.succ 0)) -
      w (e (Fin.succ (Fin.succ 0))) := by
  rw [total,total,← Equiv.sum_comp e w,Fin.sum_univ_succ (fun i => w (e i)),
    Fin.sum_univ_succ (fun i => w (e i.succ)),Fin.sum_univ_succ (fun i => w (e i.succ.succ))]
  unfold dropWt
  ring

theorem Fits.merge (r : Ready D) {w : Fin (n+2) → ℝ} (h : Fits D w)
    (e : Perm (Fin (n+2))) : Fits D (reduceWt D.B e w) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [reduceWt,add_zero]
      exact le_min r.bu (by linarith [h.lower (e 0),h.lower (e (Fin.succ 0))])
    | succ i => rw [reduceWt,add_succ];exact h.lower _
  · intro i
    cases i using Fin.cases with
    | zero => exact min_le_left _ _
    | succ i => rw [reduceWt,add_succ];exact h.upper _
  rw [reduce_total]
  exact (sub_le_self _ (spill_nn _ _ _)).trans h.cap

theorem Fits.drop {w : Fin (n+3) → ℝ} (h : Fits D w)
    (e : Perm (Fin (n+3))) : Fits D (dropWt e w) := by
  refine ⟨fun i => h.lower _,fun i => h.upper _,?_⟩
  rw [drop_total]
  linarith [h.cap,h.lower (e 0),h.lower (e (Fin.succ 0)),h.lower (e (Fin.succ (Fin.succ 0)))]

variable {w : Fin n → ℝ}
def damage (D : Data) (w : Fin n → ℝ) (p : Dist (Fin n)) :=
  avg p (fun i => avg p fun j => D.spill (w i) (w j))

theorem Fits.damage_max (r : Ready D) (h : Fits D w) (p : Dist (Fin n)) :
    damage D w p ≤ D.B :=
  avg_bound _ fun _ => avg_bound _ fun _ =>
    spill_max r (h.lower _) (h.lower _) (h.upper _) (h.upper _)

theorem Interior.damage_le [NeZero n] (r : Ready D) (h : Interior D w) :
    damage D w (flat _) ≤ 1/(D.e^2*D.B) := by
  have a := r.ep
  have b := r.Bp
  have d : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have e : (total w)*D.e ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h.cap a.le).trans h.many
  have t := pow_le_pow_left₀ (mul_nonneg (le_trans d.le h.floor) a.le) e 2
  unfold damage
  refine (avg_le _ (fun i => avg_le _ fun j => spill_le r (h.lower i) (h.lower j)
    (h.upper i) (h.upper j))).trans ?_
  simp only [flat_sum,← sum_div,← mul_sum,← sum_mul,show size (Fin n)=(n:ℝ) by simp [size]]
  rw [← total]
  field_simp
  nlinarith only [t]
