module
public import D.Decay

@[expose] public section
noncomputable section
namespace Dyadic
open Finset Real
variable {q b k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem compare_prod (S : Finset I) (f : I → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    ∏ i, f i ≤ ∏ i ∈ S, f i := by
  rw [← prod_sdiff (f:=f) (subset_univ S)]
  have aux (T : Finset I) : (∏ i ∈ T, f i) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [prod_insert hi]
      exact (mul_le_of_le_one_right (h0 i) ih).trans (h1 i)
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i) (aux _)

theorem power_mean (S : Finset I) (hb : 0 < #S)
    (f : I → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    ∏ i, f i ≤ (∑ i ∈ S, f i ^ #S) / #S := by
  apply (compare_prod S f h0 h1).trans
  have g := geom_mean_le_arith_mean S (fun _ => 1) (fun i => f i ^ #S)
    (fun _ _ => le_rfl.trans zero_le_one) (by simp [hb]) (fun i _ => pow_nonneg (h0 i) _)
  simp only [sum_const,nsmul_eq_mul,_root_.mul_one,_root_.one_mul,
    rpow_one,prod_pow] at g
  rw [Real.pow_rpow_inv_natCast (prod_nonneg fun i _ => h0 i) hb.ne'] at g
  exact g

theorem mass_product (hq : q=2^k) (hb : 0 < b)
    (v : I → ℤ) (hv : b ≤ #(univ.filter fun i => (v i:F) ≠ 0)) :
    (∑ t ∈ freq q, ∏ i, mass q (t*v i)) ≤ gap q b := by
  obtain ⟨S,hs,e⟩ := exists_subset_card_eq hv
  have hp : 0 < #S := by omega
  apply le_trans (sum_le_sum (s:=freq q) fun t _ => power_mean S hp
    (fun i => mass q (t*v i)) (fun _ => mass_nonneg _ _) (fun _ => mass_le _ _))
  rw [← sum_div,sum_comm,e,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i ∈ S, gap q b := sum_le_sum fun i hi =>
      permute_mass hq (mem_filter.mp (hs hi)).2 hb
    _ = _ := by rw [sum_const,e,nsmul_eq_mul,_root_.mul_comm]
