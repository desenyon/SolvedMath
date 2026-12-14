import Frontiers.Integrate
/-! Successive integration in order of increasing original degree. -/
noncomputable section
namespace Ice
open Finset Matrix Real MeasureTheory Stars Torus
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure X)]
variable {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]
variable {A : Matrix V V ℝ} {d : V → ℝ}
  {L r B : ℝ} {U : C → X → ℂ}

theorem eliminate_aux (fund : Funded A d) (hc : ∀ c, Continuous (U c))
    (siteB : SiteBound U L r B) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (R S : Finset V) (M N : Matrix V V ℝ) (u : ℝ)
    (dis : Disjoint S R) (red : Reduced A M S) (pair : Pair M N R)
    (cap : ∀ i ∈ R, M i i ≤ diagCost (d i))
    (hu : 0 ≤ u) (hu' : ∀ i ∈ R, 1/w (d i) ≤ u) :
    (∫ x, density U R M N x) ≤ exp ((∑ i ∈ R, target L r B (d i)) + charge r B u * credit A d S) := by
  induction R using Finset.strongInductionOn generalizing S M N u with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with e|ne
    · subst R
      have b := mul_nonneg (show 0 ≤ charge r B u by unfold charge;positivity) (fund.bound S)
      simp [density,energy,plane,quad,Real.one_le_exp_iff,b]
    obtain ⟨i,hi,mn⟩ := exists_min_image R d ne
    have ns := disjoint_right.mp dis hi
    have pos := fund.pivot_pos red ns
    let T := R.erase i
    have ni : i ∉ T := not_mem_erase _ _
    have sub : T ⊆ R := erase_subset _ _
    have eq : insert i T = R := insert_erase hi
    have pair' : Pair M N (insert i T) := by rwa [eq]
    have a := single_integral U hc siteB pair' ni pos
    have b := ih T (erase_ssubset hi) (insert i S) (update M i) (update N i)
      (1 / w (d i)) (disjoint_insert_left.mpr ⟨ni,dis.mono_right sub⟩)
      (red.advance ns pos) (pair'.step ni pos)
      (fun j hj => (diag_drop pair.sym pos j).trans (cap j (sub hj)))
      (one_div_nonneg.mpr (le_trans zero_le_one (wge (fund.deg i))))
      (by
        intro j hj
        apply one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (wge (fund.deg i)))
        exact add_le_add le_rfl (Real.log_le_log (lt_of_lt_of_le zero_lt_one (fund.deg i)) (mn j (sub hj))))
    rw [← eq,sum_insert ni]
    refine (a.trans (mul_le_mul_of_nonneg_left b (exp_pos _).le)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [spend fund red ns (cap i hi) L r B u hr hb (hu' i hi)]

theorem eliminate (fund : Funded A d) (hc : ∀ c, Continuous (U c))
    (siteB : SiteBound U L r B) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (N : Matrix V V ℝ) (pair : Pair A N univ) :
    (∫ x, density U univ A N x) ≤ exp (∑ i, target L r B (d i)) := by
  have a := eliminate_aux fund hc siteB hr hb univ ∅ A N 1 (by simp) (initial _)
    pair (fun i _ => fund.diag i) zero_le_one
    (fun i _ => (div_le_one (lt_of_lt_of_le zero_lt_one (wge (fund.deg i)))).mpr (wge (fund.deg i)))
  simpa [credit] using a
end Ice
