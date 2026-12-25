module
public import Mixed.Optimum
public import Mixed.Row

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem expand_vec {V : Sq I} (h : Orth V) (v : I → ℝ) :
    ∑ l, (V.col l ⬝ᵥ v) • V.col l = v := by
  have he : V *ᵥ (Vᵀ *ᵥ v) = v := by rw [mulVec_mulVec,h.rev,one_mulVec]
  refine Eq.trans ?_ he
  ext i
  rw [Finset.sum_apply]
  change (∑ l, (V.col l ⬝ᵥ v) * V i l) = ∑ l, V i l * (V.col l ⬝ᵥ v)
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq I] in
theorem outer_sum (v : I → ℝ) (f : I → I → ℝ) :
    vecMulVec v (∑ i, f i) = ∑ i, vecMulVec v (f i) := by
  ext i j
  simp only [vecMulVec_apply,Matrix.sum_apply,Finset.sum_apply,Finset.mul_sum]

variable (U : I → Sq I) (a : I → I → ℝ)

def mass (i k : I) := a i k * slot (family U a) i (proj ((U i).col k))

theorem mass_sum (i : I) : ∑ k, mass U a i k = disc (family U a) := by
  have h := slot_self (family U a) i
  change slot (family U a) i (rep (U i) (a i)) = _ at h
  rw [rep_sum,map_sum] at h
  simpa only [map_smul,smul_eq_mul,mass] using h

theorem slot_mixed (hu : ∀ i, Orth (U i)) (ha : Aligned U (family U a))
    (i k : I) (v : I → ℝ) :
    slot (family U a) i (vecMulVec ((U i).col k) v) =
      ((U i).col k ⬝ᵥ v) * slot (family U a) i (proj ((U i).col k)) := by
  conv_lhs => rw [← expand_vec (hu i) v]
  rw [outer_sum,map_sum,Finset.sum_eq_single k]
  · rw [vecMulVec_smul,map_smul,smul_eq_mul,proj]
  · intro l _ hl
    rw [vecMulVec_smul,map_smul,ha i k l hl.symm,smul_zero]
  · simp

theorem slot_weight (hu : ∀ i, Orth (U i)) (ha : Aligned U (family U a))
    (i : I) (v : I → ℝ) :
    slot (family U a) i (family U a i * proj v) =
      ∑ k, mass U a i k * (v ⬝ᵥ (U i).col k)^2 := by
  change slot _ _ (rep _ _ * proj v) = _
  rw [rep_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul,map_smul,smul_eq_mul]
  unfold proj
  rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,map_smul,smul_eq_mul,
    slot_mixed U a hu ha,dotProduct_comm v,mass]
  ring

def loss (i : I) (v : I → ℝ) := ∑ k, (v ⬝ᵥ (U i).col k)^2 * drop (a i) univ k
def total (v : I → ℝ) := ∑ i, loss U a i v
def budget (a : I → I → ℝ) (i : I) := ∑ k, drop (a i) univ k
def amount (a : I → I → ℝ) := ∑ i, value (a i) univ

theorem own_loss (hu : ∀ i, Orth (U i)) (i k : I) :
    loss U a i ((U i).col k) = drop (a i) univ k := by
  simp [loss,(hu i).col_dot]

theorem pay (hu : ∀ i, Orth (U i)) (ha : Aligned U (family U a)) (i j : I) :
    ∑ k, mass U a i k * loss U a j ((U i).col k) =
      ∑ l, slot (family U a) i (family U a i * proj ((U j).col l)) *
        drop (a j) univ l := by
  simp only [loss,Finset.mul_sum,slot_weight U a hu ha,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  rw [dotProduct_comm,mul_assoc]

theorem balance (hu : ∀ i, Orth (U i)) (ha : Aligned U (family U a)) :
    ∑ i, ∑ k, mass U a i k * total U a ((U i).col k) =
      ∑ j, disc (family U a) * budget a j := by
  simp only [total,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
    simp only [pay U a hu ha]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,budget,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul,slot_frame _ (hu j)]

end Mixed
