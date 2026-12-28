module
public import R.Signature
public import R.Functional

@[expose] public section
noncomputable section
namespace Ratios
open Matrix Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Mat ι}

theorem basis_pair (P : Mat ι) (i j : ι) :
    Pi.single i 1 ⬝ᵥ P *ᵥ Pi.single j 1 = P i j := by
  rw [single_dotProduct, one_mul]
  change P i ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single, mul_one]

theorem Normalized.anchor (hp : Normalized P) (o : ι) (v : ι → ℝ)
    (hv : v ⬝ᵥ P *ᵥ Pi.single o 1 = 0) : v ⬝ᵥ P *ᵥ v ≤ 0 := by
  let e : ι → ℝ := Pi.single o 1
  have he : e ⬝ᵥ P *ᵥ e = 1 := (basis_pair P o o).trans (hp.2.1 o)
  have hs : Pᵀ = P := by ext i j; exact hp.sym j i
  have hx : e ⬝ᵥ P *ᵥ v = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
    exact hv
  obtain ⟨w, hw⟩ := hp.plane
  have hn : w ⬝ᵥ e ≠ 0 := by intro h; linarith [hw e h]
  have h := hw ((w ⬝ᵥ e) • v - (w ⬝ᵥ v) • e) (by
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring)
  change v ⬝ᵥ P *ᵥ e = 0 at hv
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hv, he, hx] at h
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hn)
  linarith only [h,sq_nonneg (w ⬝ᵥ v)]

def W (P : Mat ι) (o i j : ι) := (P i o)⁻¹ * (P j o)⁻¹ * P i j

theorem Normalized.posW (hp : Normalized P) (o i j : ι) : 0 < W P o i j :=
  mul_pos (mul_pos (inv_pos.mpr (hp.1 _ _)) (inv_pos.mpr (hp.1 _ _))) (hp.1 _ _)

theorem Normalized.symW (hp : Normalized P) (o i j : ι) : W P o i j = W P o j i := by
  unfold W; rw [hp.sym i j, mul_comm (P i o)⁻¹]

theorem Normalized.quasi (hp : Normalized P) (o i j k : ι) :
    W P o i j ≤ 4 * max (W P o i k) (W P o j k) := by
  let u := fun i => (P i o)⁻¹ • (Pi.single i 1 : ι → ℝ)
  have hu (a b : ι) : u a ⬝ᵥ P *ᵥ u b = W P o a b := by
    simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,basis_pair,W]
    ring
  have ho (a : ι) : u a ⬝ᵥ P *ᵥ Pi.single o 1 = 1 := by
    simp only [u, smul_dotProduct,smul_eq_mul,basis_pair,inv_mul_cancel₀ (hp.1 a o).ne']
  have h := hp.anchor o (u i + u j - (2:ℝ) • u k) (by
    rw [sub_dotProduct,add_dotProduct,smul_dotProduct (2:ℝ),smul_eq_mul,ho,ho,ho]; norm_num)
  simp only [mulVec_sub,mulVec_add,mulVec_smul,sub_dotProduct,add_dotProduct,
    dotProduct_sub,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu] at h
  rw [hp.symW o j i,hp.symW o k i,hp.symW o k j] at h
  linarith only [h,hp.posW o i i,hp.posW o j j,hp.posW o k k,
    le_max_left (W P o i k) (W P o j k),le_max_right (W P o i k) (W P o j k)]

theorem Normalized.le_four (hp : Normalized P) (o i j : ι) : W P o i j ≤ 4 := by
  have ho (a : ι) : W P o a o = 1 := by
    rw [W,hp.2.1 o,inv_one,mul_one,inv_mul_cancel₀ (hp.1 _ _).ne']
  simpa only [ho,max_self,mul_one] using hp.quasi o i j o

def Q (P : Mat ι) (o i j : ι) := log (P i o) + log (P j o) - log (P i j)

theorem Normalized.q_eq (hp : Normalized P) (o i j : ι) :
    Q P o i j = -log (W P o i j) := by
  have ha := (hp.1 i o).ne'
  have hb := (hp.1 j o).ne'
  rw [Q,W,log_mul (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb)) (hp.1 _ _).ne',
    log_mul (inv_ne_zero ha) (inv_ne_zero hb),log_inv,log_inv]
  ring

theorem Normalized.q_min (hp : Normalized P) (o i j k : ι) :
    min (Q P o i k) (Q P o j k) ≤ Q P o i j + log 4 := by
  have h := log_le_log (hp.posW o i j) (hp.quasi o i j k)
  rw [hp.q_eq,hp.q_eq,hp.q_eq]
  rcases le_total (W P o i k) (W P o j k) with ha|ha
  · rw [max_eq_right ha,log_mul (by norm_num) (hp.posW _ _ _).ne'] at h
    exact min_le_of_right_le (by linarith)
  · rw [max_eq_left ha,log_mul (by norm_num) (hp.posW _ _ _).ne'] at h
    exact min_le_of_left_le (by linarith)

variable {d : ℕ} {r : ℝ}
def rootLog (P : Mat (Point d)) : Ker (Site d) := fun i j => Q P none (some i) (some j)

theorem uniform (hr : 0 ≤ r) (hl : r < 1) (d : ℕ) :
    ∃ b : ℝ, ∀ P : Mat (Point d), Normalized P → Φ d r (rootLog P) ≤ b := by
  obtain ⟨B,hb,ht⟩ := exists_cap (Φ d r)
  let c : Ker (Site d) := fun _ _ => log 4
  refine ⟨B * mass (Site d) c - Φ d r c, ?_⟩
  intro P hp
  rw [le_sub_iff_add_le, ← map_add]
  apply quasi_bound _ (phi_nonpos hr hl) hb ht (show 0 ≤ log 4 from log_nonneg (by norm_num))
  · intro i j
    change 0 ≤ Q P none (some i) (some j) + log 4
    rw [hp.q_eq]
    linarith [log_le_log (hp.posW none (some i) (some j)) (hp.le_four none (some i) (some j))]
  · intro i j
    simp only [Pi.add_apply,rootLog,hp.q_eq,hp.symW none (some i) (some j),c]
  · intro i j k
    simp only [Pi.add_apply,rootLog,c,min_add_add_right]
    exact add_le_add_left (hp.q_min none (some i) (some j) (some k)) _
