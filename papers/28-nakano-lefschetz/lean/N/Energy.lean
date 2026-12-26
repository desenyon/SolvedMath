module
public import N.Distance
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
variable {B C : Form}

def balance (B C : Form) (x : Vec) :=
  ∑ i, x i^2 * (2*(C i i).re - ∑ j, cost B i j)

def defect (B : Form) (x : Vec) :=
  ∑ i, ∑ j, (x i - x j)^2 * cost B i j

theorem average (B : Form) (x : Vec) :
    (∑ i, ∑ j, x i * (cost B i j * x j)) =
    (∑ i, x i^2 * ∑ j, cost B i j) - defect B x / 2 := by
  have h : (∑ i, ∑ j, x j^2 * cost B i j) = ∑ i, ∑ j, x i^2 * cost B i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [cost,add_comm]
  unfold defect
  simp only [mul_sum]
  suffices e : (∑ i, ∑ j, x i * (cost B i j * x j)) =
        ((∑ i, ∑ j, x i^2 * cost B i j) + (∑ i, ∑ j, x j^2 * cost B i j)) / 2 -
          (∑ i, ∑ j, (x i - x j)^2 * cost B i j) / 2 by
    rw [e,h]
    ring
  simp only [←sum_add_distrib,sum_div,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quadratic (B C : Form) (x : Vec) (hs : ∑ i, x i = 0) :
    x ⬝ᵥ (dist B C *ᵥ x) =
      -2 * ((∑ i, x i * (B i i).re)^2 + (∑ i, x i * (B i i).im)^2)
      - balance B C x - defect B x / 2 := by
  have h (i : I) :
      x i * ((dist B C *ᵥ x) i) =
        x i * (∑ j, x j * (C j j).re) -
        2 * (x i * (B i i).re) * (∑ j, x j * (B j j).re) -
        2 * (x i * (B i i).im) * (∑ j, x j * (B j j).im) +
        (∑ j, x i * (cost B i j * x j)) - x i^2 * (2 * (C i i).re) := by
    simp only [mulVec,dotProduct,dist,of_apply,sub_mul,add_mul,ite_mul,zero_mul,
      sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    have e : (∑ j, (C i i).re * x j) = 0 := by rw [←mul_sum,hs,mul_zero]
    rw [e]
    simp only [mul_assoc,add_mul,sum_add_distrib,←mul_sum]
    simp only [mul_comm (x _)]
    ring
  rw [dotProduct]
  simp only [h,sum_sub_distrib,sum_add_distrib]
  rw [average]
  unfold balance
  simp only [mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hs]
  ring

theorem strict (h : Positive 1 B C) (g : Positive 1 Bᴴ C) (x : Vec)
    (hs : ∑ i, x i = 0) (hx : x ≠ 0) :
    x ⬝ᵥ (dist B C *ᵥ x) < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hb : 0 < balance B C x :=
    sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominance h g j).le))
      ⟨i,mem_univ i,mul_pos (sq_pos_of_ne_zero hi) (sub_pos.mpr (dominance h g i))⟩
  have hd : 0 ≤ defect B x :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (cost_nonneg _ _ _)
  rw [quadratic _ _ _ hs]
  linarith [sq_nonneg (∑ i, x i * (B i i).re),sq_nonneg (∑ i, x i * (B i i).im)]
end Nakano
