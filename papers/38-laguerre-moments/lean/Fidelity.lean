import Laguerre

open Set MeasureTheory Matrix
open scoped Kronecker

-- Restate the source problem with entries, sums and products only.
example (m : ℕ) (hm : 4 ≤ m) (A : Fin m → Fin m → ℝ)
    (h : (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ i j, A i j = if i = j then a+b else b) ∨
      (∀ i j, A i j = if i = j then 1 else -1/((m:ℝ)-1))) :
    ∃ μ : Measure ℝ, μ univ = 1 ∧ μ (Iio 0) = 0 ∧
      ∀ k : ℕ, Integrable (fun x => x ^ k) μ ∧
        (∑ σ : Equiv.Perm (Fin k × Fin m), ∏ i, A (σ i).2 i.2) =
          (k.factorial:ℝ)^m * ∫ x, x^k ∂μ := by
  have hh : (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ of A = a • (1 : Matrix (Fin m) (Fin m) ℝ) +
        b • of (fun _ _ => (1:ℝ))) ∨
      of A = of (fun i j => if i = j then (1:ℝ) else -(1/((m:ℝ)-1))) := by
    rcases h with ⟨a,b,ha,hb,e⟩|e
    · left
      refine ⟨a,b,ha,hb,?_⟩
      ext i j
      by_cases hij : i = j <;> simp [e,one_apply,hij]
    · right
      ext i j
      simp [e,neg_div]
  obtain ⟨μ,hμ,hs,hk⟩ := Lag.eriksson_7_3 m hm (of A) hh
  refine ⟨μ,measure_univ,by simpa using hs,fun k => ⟨(hk k).1,?_⟩⟩
  have he := (div_eq_iff (show (k.factorial:ℝ)^m ≠ 0 by positivity)).mp (hk k).2
  rw [mul_comm]
  simpa [permanent,kroneckerMap_apply] using he
