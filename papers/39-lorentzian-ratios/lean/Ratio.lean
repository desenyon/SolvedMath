module
public import R.Exponent

@[expose] public section
noncomputable section
namespace Ratios
open Real Finset

theorem no_uniform_bound (C : ℝ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (a : Fin n → Fin n → ℝ),
      (∑ i, ∑ j ∈ univ.filter (i < ·), a i j) = -1 ∧
      (∃ B : ℝ, 0 < B ∧ ∀ P : Mat (Fin n), Normalized P → ratio a P ≤ B) ∧
      ∃ P : Mat (Fin n), Normalized P ∧ C < ratio a P := by
  let T := max 1 C
  obtain ⟨d,r,hr,hl,hc,hw,he⟩ := large T (lt_of_lt_of_le one_pos (le_max_left _ _))
  let n := Fintype.card (Point d)
  let e := Fintype.equivFin (Point d)
  refine ⟨n,Fintype.card_pos,coeff (form e r),form_sum e hc,?_,?_⟩
  · obtain ⟨b,hb⟩ := uniform hr hl d
    refine ⟨exp ((cost d r)⁻¹ * b),exp_pos _,fun P hp => ?_⟩
    rw [form_prod e r hp,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hb _ (hp.pull e)) (inv_pos.mpr hc).le
  · refine ⟨_,hw.pull e.symm,?_⟩
    have ha : ((witness d r).submatrix e.symm e.symm).submatrix e e = witness d r := by
      ext i j
      simp
    rw [form_prod e r (hw.pull e.symm),ha]
    have ht : T < (cost d r)⁻¹ * Φ d r (rootLog (witness d r)) := by
      rw [inv_mul_eq_div,lt_div_iff₀ hc]
      exact he
    exact lt_of_le_of_lt (le_max_right 1 C)
      (ht.trans (lt_of_lt_of_le (lt_add_one _) (add_one_le_exp _)))

def bounds {n : ℕ} (a : Fin n → Fin n → ℝ) : Set ℝ :=
  {b | 0 < b ∧ ∀ P : Mat (Fin n), Normalized P → ratio a P ≤ b}

theorem unbounded_optima (C : ℝ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (a : Fin n → Fin n → ℝ),
      (∑ i, ∑ j ∈ univ.filter (i < ·), a i j) = -1 ∧
      (bounds a).Nonempty ∧ C < sInf (bounds a) := by
  obtain ⟨n,hn,a,ha,hb,P,hp,he⟩ := no_uniform_bound C
  exact ⟨n,hn,a,ha,hb,he.trans_le (le_csInf hb fun _ h => h.2 P hp)⟩
