module
public import C.Ratio

@[expose] public section
noncomputable section
namespace LongCycles
open Matrix Real Finset Filter Topology
variable {p : ℕ} [NeZero p]

def phase (i : Fin p) := (i.val:ℝ)*(π-π/p)

theorem phase_step (ho : Odd p) (i : Fin p) :
    cos (phase (i+1)-phase i) = -cos (π/p) := by
  unfold phase
  by_cases h : i.val+1 < p
  · rw [Fin.val_add_one_of_lt' h,Nat.cast_add,Nat.cast_one,
      show (i.val+1:ℝ)*(π-π/p)-i.val*(π-π/p) = π-π/p by ring,cos_pi_sub]
  have h1 : 1 < p ∨ p = 1 := by have := NeZero.pos p; omega
  rcases h1 with h1|h1
  · have he : (i+1).val = 0 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h1,show i.val+1=p by omega,Nat.mod_self]
    obtain ⟨k,hk⟩ := ho
    have hp : (p:ℝ) ≠ 0 := by positivity
    have ha : (p:ℝ) = 2*k+1 := by exact_mod_cast hk
    have hb : (i.val:ℝ)+1 = p := by exact_mod_cast (show i.val+1=p by omega)
    have hc : (p:ℝ)*(π-π/p) = k*(2*π) := by
      rw [mul_sub,mul_div_cancel₀ _ hp,ha]
      ring
    rw [he,Nat.cast_zero,zero_mul,zero_sub,cos_neg,
      show (i.val:ℝ)*(π-π/p) = k*(2*π)-(π-π/p) by rw [← hc,← hb]; ring,
      cos_nat_mul_two_pi_sub,cos_pi_sub]
  · subst p; simp

def starX : Index p → ℝ := Sum.elim (fun i => cos (phase i)) (fun _ => 0)
def starY : Index p → ℝ := Sum.elim (fun i => sin (phase i)) (fun _ => 0)
def polygon (p : ℕ) [NeZero p] (a : ℝ) : Mat (Index p) :=
  vecMulVec (fun _ => 1) (fun _ => 1) - a • (vecMulVec starX starX + vecMulVec starY starY)

theorem polygon_entry (a : ℝ) (i j : Index p) :
    polygon p a i j = 1-a*(starX i*starX j + starY i*starY j) := by
  simp [polygon,vecMulVec,mul_add]

theorem polygon_ok (p : ℕ) [NeZero p] {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Lorentz (polygon p a) := by
  have hs : (polygon p a).IsHermitian := by
    ext i j
    simp [polygon_entry,mul_comm]
  have ht : Plane (polygon p a) := by
    refine ⟨fun _ => 1,fun v hv => ?_⟩
    have hl (u : Index p → ℝ) : v ⬝ᵥ vecMulVec u u *ᵥ v = (u ⬝ᵥ v)^2 := by
      rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm v,sq]; rfl
    rw [polygon,sub_mulVec,dotProduct_sub,hl,hv,smul_mulVec,dotProduct_smul,smul_eq_mul,
      add_mulVec,dotProduct_add,hl,hl]
    nlinarith [mul_nonneg ha.le (add_nonneg (sq_nonneg (starX ⬝ᵥ v)) (sq_nonneg (starY ⬝ᵥ v)))]
  refine ⟨fun i j => ?_,hs,plane_spectral hs ht⟩
  rw [polygon_entry]
  cases i with
  | inr i => simp [starX,starY]
  | inl i =>
    cases j with
    | inr j => simp [starX,starY]
    | inl j =>
      change 0 < 1-a*(cos (phase i)*cos (phase j)+sin (phase i)*sin (phase j))
      rw [← cos_sub]
      linarith [mul_le_of_le_one_right ha.le (cos_le_one (phase i - phase j))]

theorem polygon_ratio (ho : Odd p) (a : ℝ) :
    ratio (polygon p a) = (1+a*cos (π/p))^p := by
  have he (i : Fin p) : polygon p a (A i) (A (i+1)) = 1+a*cos (π/p) := by
    rw [polygon_entry]
    change 1-a*(cos (phase i)*cos (phase (i+1))+sin (phase i)*sin (phase (i+1))) = _
    rw [← cos_sub,← cos_neg,neg_sub,phase_step ho]
    ring
  unfold ratio
  simp_rw [he]
  simp [polygon_entry,B,D,starX,starY]

theorem cycle_lub (hp : 7 ≤ p) (ho : Odd p) :
    IsLUB {r | ∃ P : Mat (Index p), Lorentz P ∧ ratio P = r} ((1+cos (π/p))^p) := by
  constructor
  · rintro _ ⟨P,hP,rfl⟩
    exact upper hp ho hP
  · intro b hb
    have hc : Continuous (fun a : ℝ => (1+a*cos (π/p))^p) := by fun_prop
    have ht := hc.continuousWithinAt (x := 1) (s := Set.Iio 1)
    have h : (1+1*cos (π/p))^p ≤ b := by
      apply le_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with a ha
      exact hb ⟨polygon p a,polygon_ok p ha.1 ha.2,polygon_ratio ho a⟩
    simpa using h
