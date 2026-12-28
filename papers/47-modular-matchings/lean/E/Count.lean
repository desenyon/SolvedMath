module
public import E.Packing

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {I Y : Type} [Fintype I]
def hits (f : I → Y) := ∑ i, ∑ j, ind (f i = f j)

theorem hits_nonneg (f : I → Y) : 0 ≤ hits f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _

variable [DecidableEq Y]
theorem counts (G : Finset I) (f : I → Y) :
    (G.card : ℝ)^2 ≤ ((G.image f).card : ℝ) * hits f := by
  let S := G.image f
  let N (y : Y) := ∑ i ∈ G, ind (f i = y)
  have eq (y : Y) : N y = ∑ _i ∈ G.filter (fun i => f i = y), (1:ℝ) := by
    simp only [N,sum_filter,ind]
    exact sum_congr rfl fun i _ => by by_cases w : f i = y <;> simp [w]
  have sub (i : I) : N (f i) ≤ ∑ j, ind (f i = f j) := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=G) (f:=fun j => ind (f i = f j)) (fun _ => ind_nonneg _))
    exact sum_le_sum fun j _ => ind_mono Eq.symm
  have map : ∀ i ∈ G, f i ∈ S := fun _ hi => mem_image_of_mem f hi
  have h₁ : ∑ y ∈ S, N y = (G.card : ℝ) := by
    simp only [eq]
    rw [sum_fiberwise_of_maps_to map (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
  have h₂ : ∑ y ∈ S, (N y)^2 ≤ hits f := calc
    _ = ∑ y ∈ S, ∑ i ∈ G.filter (fun i => f i = y), N (f i) := by
      apply sum_congr rfl
      intro y _
      rw [sq,eq y,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [one_mul,(mem_filter.mp hi).2,eq]
    _ = ∑ i ∈ G, N (f i) := sum_fiberwise_of_maps_to map _
    _ ≤ _ := (sum_le_sum fun i _ => sub i).trans
      (sum_le_univ_sum_of_nonneg (fun i => sum_nonneg fun j _ => ind_nonneg _))
  have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) N
  simp only [one_mul,h₁,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  exact c.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))

theorem contract {p e c : ℝ} {B : ℕ} (f : I → Y) (G : Finset I)
    (many : Fintype.card I ≤ G.card + B) (he : 0 < e) (hc : 0 ≤ c) (hp : p ≤ 1)
    (h : ((G.image f).card : ℝ) * (p-3*e) ≤ c) :
    size I ^ 2 * p ≤ c * hits f + 3*e*size I ^ 2 + 2*B*size I := by
  have a : size I ≤ (G.card : ℝ) + B := by unfold size; exact_mod_cast many
  have b : (G.card : ℝ) ≤ size I := by unfold size; exact_mod_cast card_le_univ G
  have t : size I ^ 2 ≤ (G.card : ℝ)^2 + 2*B*size I := by
    have n : 0 ≤ size I := (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr a)
      (show 0 ≤ size I + G.card by positivity),mul_le_mul_of_nonneg_left b (Nat.cast_nonneg B)]
  have u : 0 ≤ 2*(B:ℝ)*size I := by unfold size; positivity
  rcases le_total p (3*e) with d|d
  · linarith [mul_le_mul_of_nonneg_left d (sq_nonneg (size I)),mul_nonneg hc (hits_nonneg f)]
  have k := (mul_le_mul_of_nonneg_right (t.trans (add_le_add_left (counts G f) _))
    (sub_nonneg.mpr d))
  linarith [mul_le_mul_of_nonneg_right h (hits_nonneg f),
    mul_le_mul_of_nonneg_left (show p-3*e ≤ 1 by linarith) u]
