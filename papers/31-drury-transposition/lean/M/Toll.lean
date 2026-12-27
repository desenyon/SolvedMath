module
public import M.Survive

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum
open scoped ComplexConjugate

variable [Start] {n l : ℕ}
omit [Start] in
theorem norm_row {z : ℂ} (hz : ‖z‖ = 1) (h : ℝ) (hh : 0 ≤ h) (d : D) :
    ‖row z h d‖ = if d = 2 then h else 1 := by
  fin_cases d <;> simp [row,hz,abs_of_nonneg hh]

theorem norm_word (x : State n l) (e : rim x = (fun _ => 0)) :
    ‖word (array n l) x‖ = ∏ s, height n l s.val ^ count (layer x s) 2 := by
  have hn (i : Idx n l) : 0 ≤ level i := by
    rcases i with i|⟨s,j⟩
    · exact le_rfl
    · exact height_nn n (bounds s).1 (bounds s).2
  rw [word,norm_prod,Fintype.prod_sum_type,Fintype.prod_sigma]
  have a (i : Fin (n-tri l)) : x (inl i) = 0 := congrFun e i
  simp only [array,norm_row (phase_unit _) _ (hn _),a,show (0:D) ≠ 2 by decide,
    ↓reduceIte,prod_const_one,one_mul]
  apply prod_congr rfl
  intro s _
  change ∏ j : Fin s.val, (if layer x s j = 2 then height n l s.val else 1) = _
  rw [prod_ite,prod_const,prod_const_one,mul_one,count_card,Fintype.card_subtype]

theorem toll_total (hl : 1 ≤ l) :
    ∑ y : Body l → D, ∏ s : Rings l, toll l (fun i => y ⟨s,i⟩) ≤ reserve := by
  let f := fun (s : Rings l) (u : Fin s.val → D) => toll l u
  have e : (∑ y : Body l → D, ∏ s : Rings l, toll l (fun i => y ⟨s,i⟩)) =
      ∏ s, ∑ x, f s x := by
    rw [Fintype.prod_sum f]
    exact Fintype.sum_equiv (piCurry (β:=fun s : Rings l => Fin s.val) (fun _ _ => D))
      _ _ fun _ => rfl
  rw [e]
  refine le_trans ?_ (reserve_bound hl)
  have a : (∏ s ∈ Icc first l, mass l s) ≤ ∏ s ∈ Icc 1 l, mass l s := by
    apply prod_le_prod_of_subset_of_one_le₀
    · exact Icc_subset_Icc first_one le_rfl
    · intro s hs
      exact mass_nn (first_one.trans (mem_Icc.mp hs).1) (mem_Icc.mp hs).2
    · intro s hs _
      have := side_nn l s
      have := axis_pos (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
      unfold mass; exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ a
  rw [←prod_coe_sort (Icc first l)]
  exact prod_le_prod₀ (fun s _ => sum_nonneg fun _ _ => toll_nn (bounds s).1 (bounds s).2 _)
    (fun s _ => toll_sum (bounds s).1 (bounds s).2)

end Remainder
