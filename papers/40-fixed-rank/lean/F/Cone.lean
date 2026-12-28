module
public import F.Frame

@[expose] public section
noncomputable section
namespace Fixed
open Matrix Real Ratios Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def across (f : ι → Bool) (t : ℝ) : Mat ι :=
  Matrix.of fun i j => if f i = f j then 1 else exp t

theorem across_ok (f : ι → Bool) {t : ℝ} (ht : 0 ≤ t) : Normalized (across f t) := by
  apply normalized_of_plane
  · intro i j; simp only [across,of_apply]; split <;> positivity
  · intro i; simp [across]
  · intro i j; simp [across,eq_comm]
  · refine ⟨fun _ => 1,fun v hv => ?_⟩
    simp only [dotProduct,one_mul] at hv
    let z := fun i => if f i then (1:ℝ) else -1
    have h (i j : ι) : v i * (across f t i j * v j) =
        ((1+exp t)/2) * (v i*v j) - ((exp t-1)/2) * ((v i*z i)*(v j*z j)) := by
      cases hi : f i <;> cases hj : f j <;> simp [z,across,hi,hj] <;> ring
    have e : v ⬝ᵥ across f t *ᵥ v =
        ((1+exp t)/2) * (∑ i, v i)^2 - ((exp t-1)/2) * (∑ i, v i*z i)^2 := by
      simp only [dotProduct,mulVec,sq,sum_mul_sum]
      simp only [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    rw [e,hv,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr ht))
      (by norm_num)) (sq_nonneg _))

omit [DecidableEq ι] in
theorem across_rank (f : ι → Bool) (t : ℝ) : (across f t).rank ≤ 2 := by
  let A : Matrix ι Bool ℝ := Matrix.of fun i b => if f i = b then 1 else 0
  let B : Matrix Bool ι ℝ := Matrix.of fun b j => if b = f j then 1 else exp t
  have he : across f t = A*B := by
    ext i j
    cases hi : f i <;> cases hj : f j <;> simp [across,A,B,mul_apply,hi,hj]
  rw [he]
  exact (rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp))

variable {n : ℕ}

def ratio (a : K (Fin n)) (P : Mat (Fin n)) :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), (P i j) ^ a i j

def upper (a : K (Fin n)) : K (Fin n) := fun i j => if i < j then a i j else 0

theorem exponent_sum (a : K (Fin n)) :
    val (upper a) (fun _ _ => 1) = ∑ i, ∑ j ∈ univ.filter (i < ·), a i j := by
  simp only [val,upper,mul_one,sum_filter]

theorem product_eq (a : K (Fin n)) {P : Mat (Fin n)} (hp : Normalized P) :
    ratio a P = exp (val (upper a) (fun i j => log (P i j))) := by
  simp only [ratio,val,upper,ite_mul,zero_mul,← sum_filter,exp_sum]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
    rw [rpow_def_of_pos (hp.1 i j),mul_comm]

def BoundedAtTwo (a : K (Fin n)) := ∃ b : ℝ, 0 < b ∧ ∀ P : Mat (Fin n), Normalized P → P.rank ≤ 2 → ratio a P ≤ b

theorem BoundedAtTwo.test {a : K (Fin n)} (ha : BoundedAtTwo a) : Test (upper a) := by
  obtain ⟨b,hb,hh⟩ := ha
  refine ⟨fun i => by simp [upper],fun f => ?_⟩
  by_contra! h
  let t := (|log b|+1) / val (upper a) (sep f)
  have ht : 0 ≤ t := by unfold t; positivity
  have he := hh _ (across_ok f ht) (across_rank _ _)
  have eq : (fun i j => log (across f t i j)) = fun i j => t * sep f i j := by
    funext i j; by_cases hi : f i=f j <;> simp [across,sep,hi]
  rw [product_eq _ (across_ok f ht),eq,val_scale,← le_log_iff_exp_le hb] at he
  unfold t at he
  rw [div_mul_cancel₀ _ h.ne'] at he
  linarith [le_abs_self (log b)]
