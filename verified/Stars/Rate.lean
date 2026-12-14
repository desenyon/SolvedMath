import Stars.Copies
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The growth constant over all n-vertex simple graphs. -/
noncomputable section
namespace Stars
open Filter Topology
def attainable (n : ℕ) : Set ℕ :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E)
    (_ : DecidableEq E) (G : Host V E), Fintype.card V = n ∧ G.count = z}
def M (n : ℕ) := sSup (attainable n)

lemma feasible {n z : ℕ} (h : z ∈ attainable n) : z^6 ≤ 102^n := by
  obtain ⟨V,E,hV,dV,hE,dE,G,rfl,rfl⟩ := h
  exact G.sharp_upper
lemma bounded (n : ℕ) : BddAbove (attainable n) :=
  ⟨102^n, fun z hz => (Nat.le_self_pow (by decide : 6 ≠ 0) z).trans (feasible hz)⟩

lemma example_graph (n : ℕ) : 102^(n/6) ∈ attainable n := by
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    copies (n/6) (n%6),?_,copies_count _ _⟩
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,BV,B3]
  omega

theorem maximum_attained (n : ℕ) : M n ∈ attainable n :=
  Nat.sSup_mem ⟨_,example_graph n⟩ (bounded n)

theorem lower (n : ℕ) : 102^(n/6) ≤ M n := le_csSup (bounded n) (example_graph n)

theorem upper (n : ℕ) : M n ^ 6 ≤ 102^n := feasible (maximum_attained n)

theorem exact_multiple (k : ℕ) : M (6*k) = 102^k := by
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (Nat.zero_le _)
    rw [←pow_mul,Nat.mul_comm k]; exact upper _
  · simpa using lower (6*k)

private lemma root_upper (n : ℕ) (hn : 0 < n) :
    (M n : ℝ)^(1/(n:ℝ)) ≤ (102:ℝ)^(1/6:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (M n : ℝ)^6)
    (show (M n : ℝ)^6 ≤ (102:ℝ)^n by exact_mod_cast upper n)
    (show 0 ≤ 1 / (6 * (n:ℝ)) by positivity)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by norm_num)] at h
  convert h using 2 <;> norm_num <;> field_simp

private lemma root_lower (n : ℕ) (hn : 0 < n) :
    (102:ℝ)^(1/6-1/(n:ℝ)) ≤ (M n : ℝ)^(1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (102:ℝ)^(n/6))
    (show (102:ℝ)^(n/6) ≤ (M n : ℝ) by exact_mod_cast lower n)
    (show 0 ≤ 1 / (n:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num)] at h
  apply le_trans _ h
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have a : (n:ℝ) ≤ 6 * ((n/6 : ℕ):ℝ) + 6 := by
    exact_mod_cast (show n ≤ 6 * (n/6) + 6 by omega)
  field_simp
  rw [div_mul_eq_div_div]; apply div_le_div_of_nonneg_right _ hn'.le
  linarith

/-- Section 7 conjecture of Colucci, Győri and Methuku. -/
theorem growth : Tendsto (fun n : ℕ => (M n : ℝ)^(1/(n:ℝ))) atTop
    (𝓝 ((102:ℝ)^(1/6:ℝ))) := by
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => 1/6-1/(n:ℝ)) atTop (𝓝 (1/6:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/6:ℝ))).sub hz
  have hl := (Real.continuousAt_const_rpow (b:=1/6) (a:=102) (by norm_num)).tendsto.comp he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_gt_atTop 0).mono root_lower) ((eventually_gt_atTop 0).mono root_upper)
end Stars
