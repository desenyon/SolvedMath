module
public import C.Estimate
public import C.Round

@[expose] public section
noncomputable section
namespace LongCycles
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace

theorem axial {a b d s : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : (d-a*b)^2 ≤ (1-a^2)*(1-b^2)) :
    (1-s^2)*((1-d)/2) ≤ (1-s*a)*(1-s*b) := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  let q := (1-s*a)*(1-s*b)+(a-s)*(b-s)
  have hq : 0 ≤ q := by
    have h0 : 0 ≤ (1-s)^2*(1+a)*(1+b) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    have h1 : 0 ≤ (1+s)^2*(1-a)*(1-b) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    unfold q
    linarith only [h0,h1]
  have hh : ((1-s^2)*(a*b-d))^2 ≤ q^2 := by
    rw [mul_pow,sub_sq_comm (a*b)]
    apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
    unfold q
    linarith only [sq_nonneg ((1-s*a)*(b-s)+(1-s*b)*(a-s))]
  have hl : (1-s^2)*(a*b-d) ≤ q := le_of_sq_le_sq hh hq
  unfold q at hl
  linarith only [hl]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem perp_bound {x y b : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hb : ‖b‖ = 1 ∨ b = 0) :
    (⟪x,y⟫-⟪x,b⟫*⟪y,b⟫)^2 ≤ (1-⟪x,b⟫^2)*(1-⟪y,b⟫^2) := by
  let r (x : V) := x - ⟪x,b⟫ • b
  have he (u v : V) : ⟪r u,r v⟫ = ⟪u,v⟫-⟪u,b⟫*⟪v,b⟫ := by
    rcases hb with h|h
    · simp only [r,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,h,real_inner_comm b v]
      ring
    · subst b; simp [r]
  have hr (u : V) (hu : ‖u‖ = 1) : ‖r u‖^2 = 1-⟪u,b⟫^2 := by
    rw [← real_inner_self_eq_norm_sq,he,real_inner_self_eq_norm_sq,hu]; ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (r x) (r y)) 2
  rw [sq_abs,mul_pow,hr x hx,hr y hy,he] at h
  exact h

variable {p : ℕ} [NeZero p]
def chord (x : Fin p → V) (i : Fin p) := (1-⟪x i, x (i+1)⟫)/2

theorem spherical (hp : 7 ≤ p) (ho : Odd p) (x : Fin p → V) (b : V)
    (hx : ∀ i, ‖x i‖ = 1) (hb : ‖b‖ = 1 ∨ b = 0) {u : ℝ} (hu : 0 ≤ u) :
    amp (weight (fun i => ⟪x i,b⟫)) u * ∏ i, chord x i ≤ K p := by
  have hz (i) : |⟪x i,b⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm ..).trans
    rcases hb with h|h <;> simp [hx,h]
  have he (i) : |⟪x i,x (i+1)⟫| ≤ 1 := by
    simpa [hx] using abs_real_inner_le_norm (x i) (x (i+1))
  refine estimate hp ho ?_ (fun i => by linarith [(abs_le.mp (he i)).2])
    (fun i => by linarith [(abs_le.mp (he i)).1]) hz ?_
    (round_bound hp ho x hx) hu
  · intro i hi hm
    unfold weight at hm
    have hl := perp_bound (hx i) (hx (i+1)) hb
    have ht : (⟪x i,x (i+1)⟫-⟪x i,b⟫*⟪x (i+1),b⟫)^2 ≤
        (⟪x i,b⟫*⟪x (i+1),b⟫)^2 := by linarith only [hl,hm]
    linarith only [le_of_sq_le_sq (by rw [sub_sq_comm]; exact ht :
      (⟪x i,b⟫*⟪x (i+1),b⟫-⟪x i,x (i+1)⟫)^2 ≤ _) hi]
  · intro s _ i
    exact axial (hz i) (hz (i+1)) (perp_bound (hx i) (hx (i+1)) hb)
