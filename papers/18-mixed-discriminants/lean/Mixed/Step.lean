module
public import Mixed.Balance
public import Mixed.Compress
public import Mixed.Spectral

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Real Finset

def Bound (I : Type*) [Fintype I] [DecidableEq I] :=
    ∀ (U : I → Sq I) (a : I → I → ℝ), (∀ i, Orth (U i)) → (∀ i, UnitRow (a i)) →
    0 ≤ disc (family U a) ∧ disc (family U a) ≤ exp (amount a)

variable {I : Type*} [Fintype I] [DecidableEq I] (U : I → Sq I) (a : I → I → ℝ)

theorem sum_gone (i : I) (f : I → ℝ) :
    ∑ j : Gone i, f j = (∑ j, f j) - f i := by
  rw [← Finset.sum_subtype (univ.erase i) (by simp)]
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (mem_univ i))

theorem mass_bound (hu : ∀ i, Orth (U i)) (ha : ∀ i, UnitRow (a i))
    (ih : ∀ i : I, Bound (Gone i)) (i k : I) :
    0 ≤ mass U a i k ∧ mass U a i k ≤
      a i k * exp (amount a - value (a i) univ - total U a ((U i).col k) + drop (a i) univ k) := by
  obtain ⟨V,hv,he⟩ := (hu i).rebase k i
  have hc (j : Gone i) : Contract (chop i (Vᵀ * family U a j * V)) := by
    apply chop_contract
    unfold family
    rw [rep_congr]
    exact rep_contract (hv.tr.times (hu j)) (ha j)
  choose W b hw hb hd using fun j => spectral_unit (hc j)
  have hT : amount b = amount a - value (a i) univ -
      total U a ((U i).col k) + drop (a i) univ k := by
    have hs (j : Gone i) : value (b j) univ =
        value (a j) univ - loss U a j ((U i).col k) := by
      have hh := hd j
      unfold family at hh
      rw [rep_congr] at hh
      rw [compress (hv.tr.times (hu j)) _ _ (hw j) hh,← he]
      rfl
    unfold amount
    simp_rw [hs]
    rw [Finset.sum_sub_distrib,sum_gone i (fun j => value (a j) univ),
      sum_gone i (fun j => loss U a j ((U i).col k)),own_loss U a hu]
    unfold total
    ring
  have hD : slot (family U a) i (proj ((U i).col k)) = disc (family W b) := by
    rw [← he,slot_proj _ _ hv,show (fun j : Gone i =>
        chop i (Vᵀ * family U a j * V)) = family W b from funext hd]
  obtain ⟨hp,hq⟩ := ih i W b hw hb
  rw [mass,hD,← hT]
  exact ⟨mul_nonneg (ha i k).1 hp,mul_le_mul_of_nonneg_left hq (ha i k).1⟩

theorem paid_row (hu : ∀ i, Orth (U i)) (ha : ∀ i, UnitRow (a i))
    (ih : ∀ i : I, Bound (Gone i)) (i : I) (hc : Certain (a i) univ) :
    disc (family U a) + (∑ k, mass U a i k * total U a ((U i).col k)) -
      disc (family U a) * budget a i ≤ exp (amount a) := by
  have ht := mul_le_mul_of_nonneg_left (row (ha i) hc) (exp_pos (amount a)).le
  rw [mul_one,Finset.mul_sum] at ht
  apply le_trans _ ht
  rw [← mass_sum U a i,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨hp,hb⟩ := mass_bound U a hu ha ih i k
  let z := total U a ((U i).col k) - budget a i
  calc
    _ = mass U a i k * (z+1) := by unfold z; ring
    _ ≤ mass U a i k * exp z := mul_le_mul_of_nonneg_left (add_one_le_exp _) hp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hb (exp_pos z).le).trans
      rw [mul_assoc,← exp_add,mul_left_comm (exp (amount a)),← exp_add]
      apply le_of_eq
      congr 2
      unfold z budget
      ring

theorem aligned_bound [Nonempty I] (hu : ∀ i, Orth (U i)) (ha : ∀ i, UnitRow (a i))
    (ih : ∀ i : I, Bound (Gone i)) (hc : ∀ i, Certain (a i) univ)
    (hd : Aligned U (family U a)) : disc (family U a) ≤ exp (amount a) := by
  have h := Finset.sum_le_sum (s := univ) fun i _ => paid_row U a hu ha ih i (hc i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,balance U a hu hd,add_sub_cancel_right] at h
  simp only [Finset.sum_const,card_univ,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem normalized [Nonempty I] (hu : ∀ i, Orth (U i)) (ha : ∀ i, UnitRow (a i))
    (ih : ∀ i : I, Bound (Gone i)) (hc : ∀ i, Certain (a i) univ) :
    disc (family U a) ≤ exp (amount a) := by
  obtain ⟨W,hw,hd,he⟩ := maximize U a hu
  exact he.trans (aligned_bound W a hw ha ih hc hd)

end Mixed
