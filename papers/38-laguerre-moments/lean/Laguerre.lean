module
public import L.FiniteProof
public import L.WideProof
public import L.Banks
public import L.WideParity

public section
namespace Lag
open Set MeasureTheory Matrix
open scoped Kronecker

theorem fabric_test : FabricTest :=
  Cert.core_rule Cert.finite_proof
    (Wide.use_wide (Pack.big_proof Pack.range_zoned Pack.tail_zoned))

/-- A single probability law works for both signs and all degrees. -/
theorem laguerre_square : ∃ μ : Measure Packet, IsProbabilityMeasure μ ∧ Moments μ ∧ Joint μ := by
  obtain ⟨μ,hμ,ht⟩ := fabric_test.film.profile.density.nested.realizes
  refine ⟨μ,⟨?_⟩,ht.moments,ht.moments.law.joint⟩
  have h := ht.moments.law 1 (by norm_num) 0 0
  have e : (μ univ).toReal = 1 := by
    simpa [mixedTerm,bt,central,bin,Measure.real] using h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),e,ENNReal.ofReal_one]

theorem all_interior (m : ℕ) : Interior m := fabric_test.interior m

theorem full_interval (m : ℕ) (hm : 4 ≤ m) (a b : ℝ) (ha : 0 < a)
    (hb : 0 ≤ a + m*b) : Stieltjes (pate (shifted m a b)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : shifted m a b = a • shifted m 1 (b/a) := by
    unfold shifted
    rw [smul_add,one_smul,smul_smul,mul_div_cancel₀ _ ha.ne']
  rw [e]
  apply pate_stieltjes
  rw [show pate (a • shifted m 1 (b/a)) =
      fun k => (a^m)^k * pate (shifted m 1 (b/a)) k from funext (pate_scale _ a)]
  suffices Admissible (pate (shifted m 1 (b/a))) from this.scale _ (by positivity)
  rcases hb.eq_or_lt with h|h
  · rw [show b/a = -1/m by field_simp; linarith]
    exact (all_interior m).endpoint hm
  apply all_interior m
  field_simp
  linarith

/-- Eriksson, Open Problem 7.3. The same measure represents every order k. -/
theorem eriksson_7_3 (m : ℕ) (hm : 4 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ M = a • (1 : Matrix (Fin m) (Fin m) ℝ) +
        b • Matrix.of (fun _ _ => (1:ℝ))) ∨
      M = Matrix.of (fun i j => if i = j then (1:ℝ) else -(1/((m:ℝ)-1)))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Ici 0)ᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun t => t^k) μ ∧
        ((Matrix.of (fun (_ _ : Fin k) => (1:ℝ))) ⊗ₖ M).permanent / (k.factorial:ℝ)^m =
          ∫ t, t^k ∂μ := by
  change Stieltjes (pate M)
  rcases hM with ⟨a,b,ha,hb,rfl⟩|rfl
  · exact (all_interior m).equi a b ha hb
  · exact (all_interior m).simplex hm
end Lag
