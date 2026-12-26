module
public import AF.Frame

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Real
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A U : Sq I}

def charge (A : Sq I) := (purity A - 1) / 16
def normal (A : Sq I) := ((tr A : ℂ)⁻¹) • A

omit [DecidableEq I] in
theorem tr_pos [Nonempty I] (h : A.PosDef) : 0 < tr A :=
  (Complex.pos_iff.mp h.trace_pos).1

omit [DecidableEq I] in
theorem normal_pos [Nonempty I] (h : A.PosDef) : (normal A).PosDef := by
  have hp := tr_pos h
  unfold normal
  rw [← Complex.ofReal_inv]
  apply h.smul
  exact Complex.pos_iff.mpr ⟨by simpa using inv_pos.mpr hp,by simp⟩

omit [DecidableEq I] in
theorem normal_trace [Nonempty I] (h : A.PosDef) : tr (normal A) = 1 := by
  rw [normal,← Complex.ofReal_inv,tr_scale,inv_mul_cancel₀ (tr_pos h).ne']

omit [DecidableEq I] in
theorem normal_restore [Nonempty I] (h : A.PosDef) :
    (tr A:ℂ) • normal A = A := by
  rw [normal,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (tr_pos h).ne'),one_smul]

theorem remove_sum (f : I → ℝ) (i : I) :
    (∑ j : Gone i, f j) = (∑ j, f j) - f i := by
  rw [← Finset.sum_erase_eq_sub (mem_univ i),Finset.sum_subtype (univ.erase i)
    (p:=fun j => j ≠ i) (by simp)]

theorem remove_le (f : I → ℝ) (h : ∀ i, 0 ≤ f i) (i : I) :
    (∑ j : Gone i, f j) ≤ ∑ j, f j := by
  rw [remove_sum]; exact sub_le_self _ (h _)

def shrink (U : Sq I) (i : I) (A : Sq I) := chop i (Uᴴ * A * U)

theorem shrink_pos (h : A.PosDef) (hu : Orth U) (i : I) : (shrink U i A).PosDef :=
  (pos_rot h hu).submatrix Subtype.val_injective

theorem shrink_trace (hu : Orth U) (i : I) (A : Sq I) :
    tr (shrink U i A) = tr A - ev U i A := by
  rw [← tr_congr hu A,tr_sum,tr_sum]
  exact remove_sum (fun j => ((Uᴴ * A * U) j j).re) i

theorem shrink_purity (hu : Orth U) (i : I) (A : Sq I) :
    purity (shrink U i A) ≤ purity A := by
  rw [← purity_congr hu A,purity_sum,purity_sum]
  apply le_trans _ (remove_le (fun j => ∑ l, Complex.normSq ((Uᴴ * A * U) l j))
    (fun _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) i)
  exact sum_le_sum (fun j _ => remove_le (fun l => Complex.normSq ((Uᴴ * A * U) l j.val))
    (fun _ => Complex.normSq_nonneg _) i)

theorem compression_cost (h : A.PosDef) (ht : tr A = 1) (hu : Orth U) (i : I)
    [Nonempty (Gone i)] :
    tr (shrink U i A) * exp (charge (normal (shrink U i A))) ≤
      exp (charge A - 7/8 * ev U i A) := by
  let B := shrink U i A
  have hb : B.PosDef := shrink_pos h hu i
  have ht' : tr B = 1 - ev U i A := by rw [shrink_trace hu,ht]
  have hp : purity (normal B) ≤ 1 := by
    simpa only [normal_trace hb,one_pow] using purity_le (normal_pos hb).posSemidef
  have hq : tr B ^ 2 * purity (normal B) ≤ purity A := by
    rw [← purity_scale,normal_restore hb]
    exact shrink_purity hu i A
  have hs : purity (normal B) ≤ purity A + 2 * ev U i A := by
    have hh : 0 ≤ 1 - tr B ^ 2 := by nlinarith [tr_pos hb,ev_pos h hu i]
    nlinarith only [hq,mul_le_mul_of_nonneg_left hp hh,sq_nonneg (tr B-1),ht']
  have hc : tr B ≤ exp (-ev U i A) := by linarith [add_one_le_exp (-ev U i A)]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,charge,charge]
  change -ev U i A + (purity (normal B) - 1) / 16 ≤ _
  linarith

theorem disc_normalize {B : I → Sq I} (h : ∀ i, (B i).PosDef) :
    disc B = (∏ i, tr (B i):ℝ) * disc (fun i => normal (B i)) := by
  have he : (fun i => (tr (B i):ℂ) • normal (B i)) = B := by
    funext i
    let _ : Nonempty I := ⟨i⟩
    exact normal_restore (h i)
  rw [Complex.ofReal_prod,← disc_scale,he]
