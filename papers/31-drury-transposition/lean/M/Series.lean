module
public import M.Phases
public import M.Mirror
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
noncomputable section
namespace Transposition
open Modulus Real Finset MeasureTheory Polynomial
open scoped ComplexConjugate

def series (n : ℕ) (c : ℕ → ℂ) (l : ℕ) (z : ℂ) := ∑ k ∈ range n, c k * z^(k+l)
def energy (p : ℂ → ℂ) := ∫ z, mass p z

theorem energy_eq (p : ℂ → ℂ) : energy p = ∫ z, ‖p z‖^2 ∂circular := by
  rw [circular_integral]; rfl

theorem energy_pos (p : ℂ → ℂ) : 0 ≤ energy p := by
  rw [energy_eq]; exact integral_nonneg fun z => sq_nonneg _

theorem pair_int (i j : ℕ) :
    Integrable (fun z : ℂ => conj z ^ i * z ^ j) circular := by
  apply (circular_pow (i+j)).mono' (by fun_prop)
  filter_upwards with z
  simp [norm_pow,pow_add]

theorem series_integral (n : ℕ) (c : ℕ → ℂ) (l : ℕ) :
    Integrable (mass (series n c l)) ∧
    energy (series n c l) = ∑ k ∈ range n, ‖c k‖^2 * (k+l).factorial := by
  let f := fun i j (z : ℂ) => (conj (c i) * c j) * (conj z ^ (i+l) * z ^ (j+l))
  have hi (i j : ℕ) : Integrable (f i j) circular := (pair_int _ _).const_mul _
  have hj (i : ℕ) : Integrable (fun z => ∑ j ∈ range n, f i j z) circular :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have h (z : ℂ) : ((‖series n c l z‖^2:ℝ):ℂ) = ∑ i ∈ range n, ∑ j ∈ range n, f i j z := by
    rw [Complex.sq_norm,←Complex.mul_conj,mul_comm,series,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,map_pow]
    unfold f; ring
  constructor
  · change Integrable (fun z => bell z • ‖series n c l z‖^2)
    apply (circular_int _).mp
    have a : Integrable (fun z => ((‖series n c l z‖^2:ℝ):ℂ)) circular := by
      simp_rw [h]; exact integrable_finsetSum _ (fun i _ => hj i)
    simpa using a.norm
  · rw [energy_eq]
    apply Complex.ofReal_injective
    rw [←integral_complex_ofReal,Complex.ofReal_sum]
    simp_rw [h]
    rw [integral_finsetSum _ (fun i _ => hj i)]
    refine sum_congr rfl fun i hi' => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j),sum_eq_single_of_mem i hi']
    · unfold f
      rw [integral_const_mul,phases,ite_eq_left_iff.mpr (by simp),Complex.ofReal_mul,Complex.ofReal_natCast,
        Complex.sq_norm,←Complex.mul_conj,mul_comm (conj _)]
    · intro j _ hji
      unfold f
      rw [integral_const_mul,phases]; simp [Ne.symm hji]

def Poly (p : ℂ → ℂ) := ∃ P : Polynomial ℂ, ∀ z, p z = P.eval z

theorem poly_roots {I : Type} [Fintype I] (a : I → ℂ) : Poly (roots a) := by
  refine ⟨∏ i, (X-C (a i)), fun z => ?_⟩
  simp [roots,eval_prod]

variable {p : ℂ → ℂ}

theorem Poly.expand (h : Poly p) : ∃ n c, p = series n c 0 := by
  obtain ⟨P,hP⟩ := h
  exact ⟨_,_,funext fun z => (hP z).trans (eval_eq_sum_range z)⟩

theorem Poly.int (h : Poly p) : Integrable (mass p) := by
  obtain ⟨n,c,rfl⟩ := h.expand
  exact (series_integral n c 0).1

theorem Poly.point (h : Poly p) (z : ℂ) : ‖p z‖^2 ≤ energy p * exp (‖z‖^2) := by
  obtain ⟨n,c,rfl⟩ := h.expand
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (sq_nonneg ‖z‖) n)
    (energy_pos _))
  rw [(series_integral n c 0).2,series]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (by intros; positivity) (by intros; positivity)
  intro i _
  rw [norm_mul,norm_pow,mul_pow,Nat.add_zero,←pow_mul,←pow_mul,mul_comm i 2]
  have : 0 < (i.factorial:ℝ) := by positivity
  apply le_of_eq; field_simp

end Transposition
