module
public import R.Geometry
public import R.Estimate

@[expose] public section
noncomputable section
namespace Ratios
open Matrix Real Finset

def model {ι : Type} {d : ℕ} (w : ι → ℝ) (x : ι → Fin d → ℝ) (a : ℝ) : Mat ι :=
  Matrix.of fun i j => w i * w j * (1 - a * ∑ k, x i k * x j k)

theorem model_plane {ι : Type} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (x : ι → Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) : Plane (model w x a) := by
  refine ⟨w, fun v hv => ?_⟩
  have he : v ⬝ᵥ model w x a *ᵥ v = (w ⬝ᵥ v)^2 -
      a * ∑ k, (∑ i, w i * v i * x i k)^2 := by
    simp only [mulVec, dotProduct,model,of_apply,sq, sum_mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin d)))]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset (Fin d))), ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_sub, sub_mul, mul_sub]
    congr 1
    · ring
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hv,zero_pow (by decide : 2 ≠ 0)]
  exact sub_nonpos.mpr (mul_nonneg ha (sum_nonneg fun _ _ => sq_nonneg _))

variable {d : ℕ} {r : ℝ}

def coord : Point d → Fin d → ℝ
  | some (false,x), k => spin (x k)
  | _, _ => 0

def factor (r : ℝ) : Point d → ℝ
  | some (false,_) => (√(1-r))⁻¹
  | _ => 1

def witness (d : ℕ) (r : ℝ) : Mat (Point d) := model (factor r) coord (r/d)

theorem fpos (hl : r < 1) (i : Point d) : 0 < factor r i := by
  have h : 0 < 1-r := sub_pos.mpr hl
  rcases i with _|⟨_|_,x⟩ <;> simp only [factor] <;> positivity

theorem witness_ok (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d) : Normalized (witness d r) := by
  apply normalized_of_plane
  · intro i j
    apply mul_pos (mul_pos (fpos hl i) (fpos hl j))
    rcases i with _|⟨_|_,x⟩ <;> rcases j with _|⟨_|_,y⟩ <;> try simp [coord]
    exact (bias_le hr hd x y).trans_lt hl
  · intro i
    rcases i with _|⟨_|_,x⟩ <;> simp [witness,model,coord,factor]
    change (√(1-r))⁻¹ * (√(1-r))⁻¹ * (1-r/d * overlap x x) = 1
    rw [overlap_self,div_mul_cancel₀ _ (by positivity),← mul_inv,← sq, sq_sqrt (by linarith),
      inv_mul_cancel₀ (by linarith)]
  · intro i j
    simp only [witness,model,of_apply]
    rw [mul_comm (factor r i)]
    simp_rw [mul_comm (coord i _)]
  · exact model_plane _ _ (by positivity)

theorem witness_log (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d) :
    rootLog (witness d r) = profile d r := by
  have he (i : Site d) : witness d r (some i) none = factor r (some i) := by
    simp [witness,model,coord,factor]
  funext i j
  rw [rootLog,Q,he,he]
  have ha := (fpos hl (some i)).ne'
  have hb := (fpos hl (some j)).ne'
  rw [← log_mul ha hb]
  rcases i with ⟨_|_,x⟩ <;> rcases j with ⟨_|_,y⟩ <;>
    simp [witness,model,coord,profile]
  have ht := (bias_pos hr hl hd x y).ne'
  unfold bias overlap at ht
  rw [log_mul (mul_ne_zero ha hb) ht]
  simp [energy,bias,overlap]

theorem large (T : ℝ) (hT : 0 < T) :
    ∃ (d : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ 0 < cost d r ∧ Normalized (witness d r) ∧
      T * cost d r < Φ d r (rootLog (witness d r)) := by
  let M := 2*(6*T + log 2 + 2)
  have hm : 0 < M := by unfold M; linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  let r := 1 - exp (-M)
  have hr : 0 ≤ r := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hl : r < 1 := sub_lt_self _ (exp_pos _)
  obtain ⟨d,hd⟩ := exists_nat_gt (max (price r) (price r * (1-r)⁻¹))
  have ha := (le_max_left _ _).trans_lt hd
  have hb := (le_max_right _ _).trans hd.le
  have hd' : 0 < d := by exact_mod_cast (price_pos r).trans ha
  have hpow : (d:ℝ) < (2:ℝ)^d := by exact_mod_cast Nat.lt_two_pow_self
  obtain ⟨hc,hc'⟩ := cost_bounds hr hl (ha.trans hpow).le
  refine ⟨d,r,hr,hl,hc,witness_ok hr hl hd',?_⟩
  rw [witness_log hr hl hd']
  apply lt_of_lt_of_le _ (profile_lower hr hl hd' hb)
  have e : log (1-r) = -M := by rw [show 1-r = exp (-M) by unfold r; ring,log_exp]
  rw [e]
  unfold M
  linarith only [mul_le_mul_of_nonneg_left hc' hT.le]
