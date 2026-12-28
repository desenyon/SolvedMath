module
public import C.Constants
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section
noncomputable section
namespace LongCycles
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace Fin.NatCast
variable {p : ℕ} [NeZero p]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem path_angle (x : Fin p → V) (hn : ∀ i, ‖x i‖ = 1) (ho : Odd p) :
    π ≤ ∑ i, angle (x i) (-x (i+1)) := by
  have h (n : ℕ) : angle (if Even n then x 0 else -x 0) (x n) ≤
      ∑ j ∈ range n, angle (x (j:Fin p)) (-x ((j:Fin p)+1)) := by
    induction n with
    | zero =>
      have hx : x 0 ≠ 0 := by intro he; simpa [he] using hn 0
      simp [angle_self hx]
    | succ n ih =>
      simp only [sum_range_succ,Nat.cast_succ,Nat.even_add_one]
      have hl := angle_le_angle_add_angle (if Even n then x 0 else -x 0) (x n) (-x ((n:Fin p)+1))
      have ht := hl.trans (add_le_add_left ih _)
      rw [← angle_neg_neg (if Even n then x 0 else -x 0) (-x ((n:Fin p)+1)),neg_neg] at ht
      by_cases he : Even n <;> simpa [he] using ht
  have hx : x 0 ≠ 0 := by intro he; simpa [he] using hn 0
  have ht := h p
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), Fin.natCast_self,angle_neg_self_of_nonzero hx] at ht
  rw [← Fin.sum_univ_eq_sum_range (fun i => angle (x i) (-x (i+1)))] at ht
  simpa using ht

omit [NeZero p] in
theorem prod_le {f : Fin p → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ p*b) : ∏ i, f i ≤ b^p := by
  have he (i : Fin p) : f i ≤ b*exp (f i / b - 1) := by
    rw [mul_comm,← div_le_iff₀ hb]
    linarith only [add_one_le_exp (f i / b - 1)]
  apply (prod_le_prod₀ (fun i _ => hf i) (fun i _ => he i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum]
  apply mul_le_of_le_one_right (by positivity)
  rw [exp_le_one_iff,sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sub_nonpos,div_le_iff₀ hb]
  simpa using hs

theorem round_bound (hp : 7 ≤ p) (ho : Odd p) (x : Fin p → V) (hn : ∀ i, ‖x i‖ = 1) :
    ∏ i, ((1 - ⟪x i, x (i+1)⟫)/2) ≤ K p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by linarith
  let f (i : Fin p) := angle (x i) (-x (i+1)) / 2
  have hm (i : Fin p) : f i ∈ Set.Icc (-(π/2)) (π/2) := by
    unfold f
    constructor <;> linarith [angle_nonneg (x i) (-x (i+1)),angle_le_pi (x i) (-x (i+1)),pi_pos]
  have he (i : Fin p) : (1 - ⟪x i, x (i+1)⟫)/2 = cos (f i)^2 := by
    have hd := cos_two_mul (f i)
    rw [show 2*f i = angle (x i) (-x (i+1)) by unfold f; ring,
      ← inner_eq_cos_angle_of_norm_eq_one (hn i) (by rw [norm_neg,hn]),inner_neg_right] at hd
    linarith
  simp_rw [he]
  rw [prod_pow,K]
  have hh : 0 < π / (2*p) := by positivity
  have ht : π / (2*p) < π/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]
  have hc := cos_pos_of_mem_Ioo (show π/(2*p) ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,ht⟩)
  refine pow_le_pow_left₀ (prod_nonneg fun i _ => cos_nonneg_of_mem_Icc (hm i))
    (prod_le hc (fun i => cos_nonneg_of_mem_Icc (hm i)) ?_) 2
  have hj := strictConcaveOn_cos_Icc.concaveOn.le_map_centerMass
    (t := univ) (w := fun _ : Fin p => (1:ℝ)) (fun _ _ => zero_le_one)
    (by simpa using hp') (fun i _ => hm i)
  simp [centerMass] at hj
  have hl : π/(2*p) ≤ (p:ℝ)⁻¹ * ∑ i, f i := by
    unfold f
    rw [← sum_div]
    have hh' := path_angle x hn ho
    field_simp
    linarith
  have hu : (p:ℝ)⁻¹ * ∑ i, f i ≤ π := by
    rw [inv_mul_le_iff₀ hp']
    have hv := sum_le_sum (s := univ) (fun i _ => (hm i).2.trans (by linarith [pi_pos] : π/2 ≤ π))
    simpa using hv
  exact (inv_mul_le_iff₀ hp').mp (hj.trans (cos_le_cos_of_nonneg_of_le_pi hh.le hu hl))
