module
public import E.Strict

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

theorem high_control (odd : (2:F) ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
    beta F (n+3) (n+2) ≤ D * (highRate F (n+1) + beta F (n+2) n +
      beta F (n+3) (n+1) + (n+4:ℝ)/size F^(n+2)) := by
  obtain ⟨δ,s⟩ := some_weight F
  have a := s.1
  have b := s.2.1
  let Y := 2 * size F ^ 3 / δ^2
  let L := Y + 1 + size F ^ 6
  let D := (1 + 4 * (1/δ))*L + 4
  have y : 0 ≤ Y := by have := size_pos F; unfold Y;positivity
  have w : 0 ≤ size F ^ 6 := by positivity
  have k : 0 < 1/δ := by positivity
  have u : 1 ≤ L := by unfold L;linarith
  have t : 0 < 1+4*(1/δ) := by positivity
  refine ⟨D,by unfold D; nlinarith,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (weak_small odd s),
    (tendsto_add_atTop_nat 3).eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop Y))] with n c g
  have m : 2 * size F ^ 3 ≤ δ^2 * size (Fin (n+3)) := by
    rw [show size (Fin (n+3)) = ((n+3:ℕ):ℝ) by simp [size]]
    exact (div_le_iff₀' (sq_pos_of_pos a)).mp g
  let Z := highRate F (n+1) + beta F (n+2) n + beta F (n+3) (n+1) + (n+4:ℝ)/size F^(n+2)
  have h : 0 ≤ highRate F (n+1) := av_nonneg fun _ => ind_nonneg _
  have r := beta_nonneg F (n+2) n
  have v := beta_nonneg F (n+3) (n+1)
  have j : 0 ≤ (n+4:ℝ)/size F^(n+2) := by have := size_pos F; positivity
  have e : irregular F n δ ≤ L*Z := by
    apply (irregular_le odd a (by linarith) m).trans
    unfold Z L Y at *
    linarith only [mul_nonneg y h,mul_nonneg y v,mul_nonneg y j,
      mul_nonneg w v,mul_nonneg w r,mul_nonneg w j,r,j]
  have l : weakRate F (n+1) δ ≤ Z := by
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+3=n+4 by ring] at c
    unfold Z
    linarith
  change _ ≤ D*Z
  unfold D
  linarith only [mass_split F n a b,heavy_le odd n a (by linarith),e,l,
    mul_le_mul_of_nonneg_left ((miss_le F n a).trans e) k.le]

theorem start_strict (odd : (2:F) ≠ 0) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∀ᶠ n : ℕ in atTop,
    size F * beta F (n+4) (n+3) ≤
    (1-c)*beta F (n+3) (n+2) + (size F+1)*beta F (n+3) (n+1) +
      beta F (n+2) n + (n+6:ℝ)/size F^(n+2) := by
  obtain ⟨D,d,g⟩ := high_control odd
  have p : 0 < D := by linarith
  have q := size_pos F
  refine ⟨1/(4*D),by positivity,by rw [div_lt_iff₀ (by positivity)]; linarith,?_⟩
  filter_upwards [g,(tendsto_add_atTop_nat 1).eventually (strict_ks odd)] with n h l
  have f := mul_le_mul_of_nonneg_left h (show 0≤1/(4*D) by positivity)
  rw [← mul_assoc,show 1/(4*D)*D=1/4 by field_simp] at f
  have a := mul_le_mul_of_nonneg_left l q.le
  rw [penalty,mul_add,mul_sub,mul_add,← mul_assoc,mul_one_div_cancel q.ne',one_mul,
    ← mul_assoc (size F) (1/(4*size F)),show size F*(1/(4*size F))=1/4 by field_simp] at a
  have b : size F*(2/size F^(n+1+3)) ≤ 2/size F^(n+2) := by
    rw [show n+1+3=n+2+2 by omega,pow_add (size F) (n+2)]
    field_simp
    linarith [size_ge F]
  have j : 0 ≤ (n:ℝ)/size F^(n+2) := by positivity
  have w : 0 ≤ 1/size F^(n+2) := by positivity
  simp only [div_eq_mul_inv] at f a b j w ⊢
  linarith only [a,b,f,j,beta_nonneg F (n+3) (n+1), beta_nonneg F (n+2) n,
    w]
