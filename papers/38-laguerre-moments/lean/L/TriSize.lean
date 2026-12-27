module
public import L.Triples
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Divided

theorem trio_norm (y : Trio) (B : ℝ) :
    ‖y‖ ≤ B ↔ |y.1| ≤ B ∧ |y.2.1| ≤ B ∧ |y.2.2| ≤ B := by
  simp [norm_prod_le_iff,Real.norm_eq_abs]

theorem triple_mul (k : ℝ) (y : Trio) (t : ℝ) (h : |t| ≤ ‖y‖) :
    |k*t| ≤ |k| *‖y‖ := by rw [abs_mul];gcongr

theorem shift_bound {u v g x : ℝ} (hx : |x| ≤ 14) (hu : |u|+|g*v| ≤ 13)
    (hv : |u|+|v| ≤ 14) : ‖sh u v g x‖ ≤ 14 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  obtain ⟨ha,hb,hc⟩ := (trio_norm y _).mp le_rfl
  rw [trio_norm]
  change |-x*y.1| ≤ _ ∧ |y.1+u*y.2.1-g*v*y.2.2| ≤ _ ∧ |v*y.2.1+u*y.2.2| ≤ _
  refine ⟨(triple_mul _ y _ ha).trans ?_,?_,?_⟩
  · rw [abs_neg];gcongr
  · refine (abs_sub _ _).trans ?_
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add ha (triple_mul u y _ hb)))
      (triple_mul (g*v) y _ hc)).trans
    linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg y)]
  refine (abs_add_le _ _).trans ((add_le_add (triple_mul v y _ hb) (triple_mul u y _ hc)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hv (norm_nonneg y)]

theorem vel_bound {u v g x : ℝ} (hx : |x| ≤ 4) (hu : |u|+|g| ≤ 4)
    (hv : |u|+|v| ≤ 4) : ‖velMap u v g x‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  obtain ⟨ha,hb,hc⟩ := (trio_norm y _).mp le_rfl
  rw [trio_norm]
  change |-x*y.1| ≤ _ ∧ |u*y.2.1-g*y.2.2| ≤ _ ∧ |v*y.2.1+u*y.2.2| ≤ _
  refine ⟨(triple_mul _ y _ ha).trans ?_,?_,?_⟩
  · rw [abs_neg];gcongr
  · refine (abs_sub _ _).trans ((add_le_add (triple_mul u y _ hb) (triple_mul g y _ hc)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg y)]
  refine (abs_add_le _ _).trans ((add_le_add (triple_mul v y _ hb) (triple_mul u y _ hc)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hv (norm_nonneg y)]

def SmallTri (u v g x : DR) :=
  |x.v| ≤ 14 ∧ |u.v|+|g.v*v.v| ≤ 13 ∧ |u.v|+|v.v| ≤ 14 ∧
  |x.w| ≤ 4 ∧ |u.w|+|(g*v).w| ≤ 4 ∧ |u.w|+|v.w| ≤ 4

theorem SmallTri.prove {u v g x : DR} (ht : SmallTri u v g x) (o : Bool) :
    Bound 24 1 14 4 (frontD u v g x o) (backD u v g x) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := ht
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i _
    let a := frontD u v g x o
    change ‖(a (parity i)).1 + unit i • (a (parity i)).2.1‖ ≤ (1:ℝ)
    rw [trio_norm]
    cases parity i <;> cases o <;> simp [a,frontD,make,abs_of_pos (unit_pos i),unit_le i]
  · intro i _
    let a := backD u v g x
    change ‖(a (parity i)).1 + unit i • (a (parity i)).2.1‖ ≤ (1:ℝ)
    cases parity i <;> simp [a,backD,delta]
  · intro i _
    change ‖(frontD u v g x o (parity i)).2.2‖ ≤ (14:ℝ)
    cases parity i
    · change ‖ContinuousLinearMap.id ℝ Trio‖ ≤ 14
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun y => by
        simp only [ContinuousLinearMap.id_apply]; linarith [norm_nonneg y])
    exact shift_bound ha hb hc
  intro i _
  change ‖(backD u v g x (parity i)).2.2‖ ≤ (4:ℝ)
  cases parity i
  · simp [backD,delta]
  exact vel_bound hd he hf
end Lag.Pack
