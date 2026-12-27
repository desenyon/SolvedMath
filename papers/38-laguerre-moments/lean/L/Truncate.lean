module
public import L.Recover
@[expose] public section
noncomputable section
namespace Lag.Layers
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a v : Data E} {N : ℕ} {B A D : ℝ}

structure Bound (N : ℕ) (B A D : ℝ) (a v : Data E) : Prop where
  b : 0 ≤ B
  normA : 0 ≤ A
  normD : 0 ≤ D
  ratio : A + D ≤ (3/4:ℝ)*(N+1)
  ca : ∀ i ≥ N, ‖coef i a‖ ≤ B
  cv : ∀ i ≥ N, ‖coef i v‖ ≤ B
  ma : ∀ i ≥ N, ‖move i a‖ ≤ A
  mv : ∀ i ≥ N, ‖move i v‖ ≤ D

namespace Bound
variable (h : Bound N B A D a v)
include h

theorem control {i : ℕ} (hi : N ≤ i) (n : ℕ) :
    ‖term i n a‖ ≤ (3/4:ℝ)^n * B ∧ ‖field i n a v‖ ≤ (3/4:ℝ)^n * B := by
  induction n generalizing i with
  | zero => rw [field_zero,pow_zero,one_mul];exact ⟨h.ca _ hi,h.cv _ hi⟩
  | succ n ih =>
    have hx := hi.trans (Nat.le_succ _)
    obtain ⟨ht,hv⟩ := ih hx
    have hu : unit i * (A+D) ≤ 3/4 := by
      rw [unit,inv_mul_le_iff₀ (by positivity)]
      have hl : (N:ℝ) ≤ i := by exact_mod_cast hi
      linarith [h.ratio]
    have hp : 0 ≤ (3/4:ℝ)^n * B := mul_nonneg (by positivity) h.b
    have hz := mul_le_mul_of_nonneg_right hu hp
    rw [mul_assoc,←mul_assoc (3/4:ℝ),←pow_succ'] at hz
    have hf {u : Data E} {y : E} {r : ℝ} (hm : ‖move i u‖ ≤ r)
        (hy : ‖y‖ ≤ (3/4:ℝ)^n * B) : ‖move i u y‖ ≤ r * ((3/4:ℝ)^n * B) :=
      ((move i u).le_opNorm _).trans (mul_le_mul hm hy (norm_nonneg _) ((norm_nonneg _).trans hm))
    rw [term,field_next,norm_smul,norm_smul,norm_unit]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left (hf ((h.ma _ hi).trans
        (le_add_of_nonneg_right h.normD)) ht) (unit_pos i).le) hz
    apply le_trans _ hz
    rw [add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hf (h.ma _ hi) hv) (hf (h.mv _ hi) ht))) (unit_pos i).le

variable [CompleteSpace E]
theorem end_bound : ‖solution N a‖ ≤ 4*B ∧ ‖rate N a v‖ ≤ 4*B := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_right B
  norm_num at hh
  exact ⟨(term_sum a N).norm_le_of_bounded hh (fun n => (h.control le_rfl n).1),
    (field_sum a v N).norm_le_of_bounded hh (fun n => (h.control le_rfl n).2)⟩
end Bound
end Lag.Layers
