module
public import M.Spill
public import M.Scalar

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix Real

variable {K I D : Type} [Fintype D] [Fintype K] [Fintype I] [LinearOrder I]

def Balanced (V : K → D → ℂ) (x : K → ℝ) :=
  ∀ i, ∑ j, ‖gram V i j‖^2 * weight (x j) = x i

variable {V : I × Bool → D → ℂ}

theorem balanced_spill (h : frame V) {x : I × Bool → ℝ}
    (hx : ∀ i, 0 < x i) (hb : Balanced V x) (i : I) (k : Bool) :
    spill (gram V) (weight ∘ x) i k = rate (x (i,k)) * weight (x (i,k)) := by
  have e := h.expand (weight ∘ x) i k
  change (∑ j, ‖gram V (i,k) j‖^2*weight (x j)) = weight (x (i,k)) + _ at e
  rw [hb] at e
  linarith [scale_weight (hx (i,k))]

theorem block_comparison (h : frame V) (hn : NoIsolates (modulusP (gram V)))
    {x : I × Bool → ℝ} (hx : ∀ i, 0 < x i) (hb : Balanced V x) (i : I) :
    2*lower (reach (modulusP (gram V)) (weight ∘ x) i / center (weight ∘ x) i)
      ≤ ∑ a : Bool, ordinate (x (i,a)) := by
  let u := weight ∘ x
  have hu : ∀ j, 0 < u j := fun j => weight_pos (hx j)
  have hz := reach_pos hu h.cor hn i
  have hv := center_pos hu i
  have hp : (reach (modulusP (gram V)) u i / center u i)^2 ≤
      rate (x (i,false))*rate (x (i,true)) := by
    rw [div_pow,div_le_iff₀ (pow_pos hv 2),center,sq_sqrt (mul_pos (hu _) (hu _)).le]
    apply le_trans (reach_sq hu i)
    unfold u
    rw [balanced_spill h hx hb,balanced_spill h hx hb]
    simp only [Function.comp_apply]
    exact le_of_eq (by ring)
  have hh := lower_pair (rate_pos (hx _)) (rate_pos (hx _)) (div_pos hz hv) hp
  unfold lower at hh
  rw [scale_rate (hx _),scale_rate (hx _)] at hh
  rw [Fintype.sum_bool,add_comm]
  exact hh

theorem comparison [Nonempty I] (h : frame V) (hn : NoIsolates (modulusP (gram V)))
    (he : Minors (modulusP (gram V))) :
    ∃ x : I × Bool → ℝ, (∀ i, 0 < x i) ∧ Balanced V x ∧
      2*log (modulusP (gram V)).permanent < ∑ j, ordinate (x j) := by
  obtain ⟨x,hx,hb⟩ := balance (squared (gram V)) (fun _ _ => sq_nonneg _) (h.surplus hn)
  have hu : ∀ j, 0 < (weight ∘ x) j := fun j => weight_pos (hx j)
  let C := modulusP (gram V)
  let v := center (weight ∘ x)
  let r := fun i => reach C (weight ∘ x) i / v i
  have hr : ∀ i, 0 < r i := fun i =>
    div_pos (reach_pos hu h.cor hn i) (center_pos hu i)
  have er (i) : ∑ j ∈ univ.erase i, Cor.scaled (C:=C) v i j = r i := by
    simp only [Cor.scaled,←sum_div]; rfl
  have ht := (h.cor.regular hn he).upper scalar_gap (h.cor.scaled_law (center_pos hu)) hr er
  refine ⟨x,hx,hb,?_⟩
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left ht (by norm_num : (0:ℝ) < 2))
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun i _ => block_comparison h hn hx hb i

end Modulus
