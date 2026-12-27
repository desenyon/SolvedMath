module
public import M.Invariant

@[expose] public section
noncomputable section
namespace Modulus
open Complex MeasureTheory
open scoped ComplexConjugate

theorem unit_sq {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm,mul_conj,←Complex.sq_norm,hu]; simp

theorem turn {u : ℂ} (hu : ‖u‖ = 1) (F : ℂ → ℂ) :
    (∫ z, F (u*z) ∂circular) = ∫ z, F z ∂circular := by
  have h (v : ℂ) (hv : ‖v‖ = 1) (G : ℂ → ℂ) :
      (∫ z : Unit → ℂ, G (v*z ()) ∂cloud Unit) = ∫ t, G t ∂circular := by
    have hn : normalized (fun _ : Unit => v) := by simp [normalized,unit_sq hv]
    have hh := (shuttle_law hn).integral_comp (shuttle_embedding hn) (fun p => G p.2)
    simp only [shuttle,observe,Fintype.sum_unique] at hh
    rw [integral_fun_fst (fun z : Unit → ℂ => G (v * z ())),integral_fun_snd] at hh
    simpa using hh
  rw [←h 1 norm_one (fun z => F (u*z))]
  simp only [one_mul]
  exact h u hu F

theorem phase_pair {m n : ℕ} (hne : m ≠ n) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ conj u ^ m * u ^ n = -1 := by
  let a := Real.pi / ((n : ℝ)-m)
  let u := exp (a*I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hn : (n:ℂ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have he : u^n = u^m * (-1) := by
    unfold u
    rw [←exp_nat_mul,←exp_nat_mul,←exp_pi_mul_I,←exp_add]
    congr 1
    unfold a; push_cast; field_simp; ring
  exact ⟨u,hu,by rw [he,←mul_assoc,←mul_pow,unit_sq hu,one_pow,one_mul]⟩

theorem phases (m n : ℕ) :
    (∫ z : ℂ, conj z ^ m * z ^ n ∂circular) =
      if m = n then (m.factorial:ℂ) else 0 := by
  split
  next e =>
    subst n
    have h (z : ℂ) : conj z ^ m * z ^ m = ((‖z‖^(2*m) : ℝ) : ℂ) := by
      rw [←mul_pow,mul_comm (conj z),mul_conj,pow_mul,Complex.sq_norm,ofReal_pow]
    simp_rw [h]
    rw [integral_complex_ofReal,circular_even,ofReal_natCast]
  next ne =>
    obtain ⟨u,hu,he⟩ := phase_pair ne
    have h := turn hu (fun z => conj z ^ m * z ^ n)
    have hh (z : ℂ) : conj (u*z) ^ m * (u*z) ^ n = -(conj z ^ m * z ^ n) := by
      rw [map_mul,mul_pow,mul_pow,mul_mul_mul_comm,he,neg_one_mul]
    simp only [hh,integral_neg] at h
    exact neg_eq_self.mp h

end Modulus
