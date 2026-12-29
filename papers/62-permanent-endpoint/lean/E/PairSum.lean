module
public import E.Transform

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def pairSum (v : I → G) (x : I × I) := v x.1 + v x.2

theorem fourth_eq (v : I → G) :
    ∑ χ : CharF G, (amp v χ)^2 = size G * hits (pairSum v) := by
  rw [← amp_sum]
  apply sum_congr rfl
  intro χ _
  have e : ∑ x, χ (pairSum v x) = (∑ i, χ (v i))^2 := by
    simp only [pairSum,Fintype.sum_prod_type,χ.map_add_eq_mul,pow_two,Finset.sum_mul,mul_sum]
    rw [sum_comm]
  rw [amp,amp,e,norm_pow]

omit [AddCommGroup G] in
theorem hist_all (v : I → G) : ∑ z, hist v z = size I := by
  rw [show (∑ z, hist v z) = ∑ i, ∑ z, ind (v i = z) from sum_comm]
  simp [ind,size]

omit [AddCommGroup G] [Fintype G] in
theorem hist_natural (v : I → G) (z : G) :
    ∃ a : ℕ, hist v z = a := by
  use (univ.filter (fun i => v i=z)).card
  simp [hist,ind]

omit [AddCommGroup G] [Fintype G] in
theorem hist_credit (v : I → G) (z : G) : 0 ≤ (hist v z)^2 - hist v z := by
  obtain ⟨a,h⟩ := hist_natural v z
  rw [h]
  cases a
  · simp
  push_cast
  nlinarith

omit [AddCommGroup G] in
theorem hits_floor (v : I → G) : size I ≤ hits v := by
  rw [← hist_all v,← hist_sum v]
  exact sum_le_sum fun z _ => sub_nonneg.mp (hist_credit v z)

omit [AddCommGroup G] in
theorem cross_count (v w : I → G) :
    ∑ i, ∑ j, ind (v i=w j) = ∑ z, hist v z * hist w z := by
  simp only [hist,Finset.sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun z i => ∑ j, ind (v i=z)*ind (w j=z))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (w j) (mem_univ _)]
  · rw [yes rfl,mul_one]
  intro z _ ne
  rw [no ne.symm,mul_zero]

theorem pair_target (v : I → G) (z : G) :
    ∑ i, ∑ j, ind (v i + v j = z) ≤ hits v := by
  let w := fun j => z - v j
  have e : hits w = hits v := by simp [hits,w]
  simp only [← eq_sub_iff_add_eq]
  rw [cross_count v w]
  have a := sum_le_sum (s:=univ) (fun x _ => show 2 * (hist v x * hist w x) ≤
      (hist v x)^2 + (hist w x)^2 by nlinarith [sq_nonneg (hist v x - hist w x)])
  rw [← mul_sum,sum_add_distrib,hist_sum,hist_sum,e] at a
  linarith

omit [Fintype G] in
theorem quad_sum (v : I → G) :
    hits (pairSum v) = ∑ a, ∑ b, ∑ c, hist v (v a + v b - v c) := by
  simp only [hits,pairSum,Fintype.sum_prod_type,hist,eq_sub_iff_add_eq]
  simp only [add_comm,eq_comm]
