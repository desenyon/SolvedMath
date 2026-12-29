module
public import E.PairSum
public import E.Gain

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

theorem credit_pair (v : I → G) (c : I) :
    ∑ a, ∑ b, ((hist v (v a+v b-v c))^2 - hist v (v a+v b-v c))
    ≤ hits v * (hits v - size I) := by
  let h := fun z => (hist v z)^2 - hist v z
  have cp (a b : I) : h (v a+v b-v c) = ∑ z, ind (v a+v b = z + v c) * h z := by
    simp [ind,← sub_eq_iff_eq_add]
  change ∑ a, ∑ b, h (v a+v b-v c) ≤ _
  simp only [cp]
  have swap (a : I) : ∑ b, ∑ z, ind (v a + v b = z + v c) * h z =
      ∑ z, ∑ b, ind (v a + v b = z + v c) * h z := sum_comm
  simp only [swap]
  rw [sum_comm]
  simp only [← sum_mul]
  have w : ∑ z, h z = hits v - size I := by
    simp only [h,sum_sub_distrib,hist_sum,hist_all]
  rw [← w,mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (pair_target v _) (hist_credit _ _)

theorem credit_whole (v : I → G) :
    ∑ a, ∑ b, ∑ c, ((hist v (v a+v b-v c))^2 - hist v (v a+v b-v c))
    ≤ size I * (hits v * (hits v - size I)) := by
  have h := sum_le_sum (s:=univ) fun c _ => credit_pair v c
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun _ _ => sum_comm

theorem energy_general (v : I → G) : hits (pairSum v) ≤ size I ^ 2 * hits v := by
  have h (χ : CharF G) : amp v χ ≤ size I ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (norm_sum_le _ _).trans
    simp [size]
  apply le_of_mul_le_mul_left _ (size_pos G)
  rw [← fourth_eq,mul_left_comm,← amp_sum,mul_sum]
  exact sum_le_sum fun χ _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (h χ) (sq_nonneg _)

def triples (P : I → I → I → Prop) := ∑ a, ∑ b, ∑ c, ind (P a b c)

theorem energy_small [Nonempty I] (v : I → G) (P : I → I → I → Prop)
    (w : ∀ a b c d, v a+v b = v c+v d → P a b c) (big : ¬size I^3 ≤ 16*triples P) :
    hits (pairSum v) ≤ size I^2 / 2 * (hits v - size I) + 16*triples P := by
  have low := hits_floor v
  have npos := size_pos I
  have hpos := npos.trans_le low
  have point (a b c : I) :
      4*hits v*size I * hist v (v a+v b-v c) ≤
      16*(hits v)^2*ind (P a b c) +
      (size I)^2*((hist v (v a+v b-v c))^2 - hist v (v a+v b-v c)) := by
    by_cases p : P a b c
    · rw [yes p,mul_one]
      let y := hist v (v a+v b-v c)
      have z : 0 ≤ y := sum_nonneg fun _ _ => ind_nonneg _
      have u := mul_le_mul_of_nonneg_right low (mul_nonneg npos.le z)
      linarith only [u,sq_nonneg (size I*y-3*hits v),sq_nonneg (hits v),
        mul_nonneg hpos.le (mul_nonneg npos.le z)]
    have e : hist v (v a+v b-v c) = 0 := by
      by_contra q
      obtain ⟨d,hd⟩ := hist_witness q
      exact p (w a b c d (by rw [hd]; abel))
    rw [no p,e]
    norm_num
  have s := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ =>
    sum_le_sum (s:=univ) fun c _ => point a b c
  simp only [sum_add_distrib,← mul_sum,← quad_sum] at s
  have r := mul_le_mul_of_nonneg_left (credit_whole v) (sq_nonneg (size I))
  have t := mul_le_mul_of_nonneg_left (le_of_not_ge big)
    (mul_nonneg hpos.le (sub_nonneg.mpr low))
  have g : 0 ≤ triples P :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have u := mul_nonneg (mul_nonneg hpos.le npos.le) g
  have b := mul_nonneg (mul_nonneg (pow_nonneg npos.le 3) hpos.le) (sub_nonneg.mpr low)
  apply le_of_mul_le_mul_left _ (show 0 < 4*hits v*size I by positivity)
  unfold triples at *
  linarith only [s,r,t,u,b]

theorem energy_cut [Nonempty I] (v : I → G) (P : I → I → I → Prop)
    (w : ∀ a b c d, v a+v b = v c+v d → P a b c) :
    hits (pairSum v) ≤ size I^2 * (hits v - size I) + 16*triples P := by
  by_cases big : size I^3 ≤ 16*triples P
  · linarith only [energy_general v,big]
  linarith only [energy_small v P w big,
    mul_nonneg (sq_nonneg (size I)) (sub_nonneg.mpr (hits_floor v))]
