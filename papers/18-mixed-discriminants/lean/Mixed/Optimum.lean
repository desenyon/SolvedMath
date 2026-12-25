module
public import Mixed.Turn

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Finset Function

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem compact_orth (I : Type*) [Fintype I] [DecidableEq I] :
    IsCompact {U : Sq I | Orth U} := by
  have h : IsCompact {x : I → I → ℝ | ∀ i j, x i j ∈ Set.Icc (-1) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hh : Continuous (Matrix.of : (I → I → ℝ) → Sq I) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  apply (h.image hh).of_isClosed_subset
  · exact isClosed_eq (show Continuous (fun U : Sq I => Uᵀ * U) by fun_prop) continuous_const
  · intro U hu
    refine ⟨fun i j => U i j,?_,rfl⟩
    change Orth U at hu
    intro i j
    have he : U i j ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => U i j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hu.weight i).le
    constructor <;> dsimp <;> nlinarith

theorem continuous_disc : Continuous (disc (I := I)) := by
  unfold disc
  fun_prop

theorem continuous_slot (A : I → Sq I) (i : I) :
    Continuous (fun M => slot A i M) := by
  simp only [slot_eq,disc_update]
  fun_prop

theorem choose_basis (A : I → Sq I) (i : I) (hs : ∀ j, (A j)ᵀ = A j)
    (a : I → ℝ) (U : Sq I) (hu : Orth U) (he : A i = rep U a)
    (hm : ∀ V : Sq I, Orth V → slot A i (rep V a) ≤ disc A) :
    ∃ W : Sq I, Orth W ∧ A i = rep W a ∧ ∀ k l, k ≠ l →
      slot A i (vecMulVec (W.col k) (W.col l)) = 0 := by
  let b (k : I) : ℝ := ((Fintype.equivFin I k).val : ℝ)
  have hb : Injective b := fun _ _ h => (Fintype.equivFin I).injective
    (Fin.ext (Nat.cast_injective (R := ℝ) h))
  let S := {W : Sq I | Orth W} ∩ {W : Sq I | rep W a = A i}
  have hc : IsCompact S := (compact_orth I).inter_right
    (isClosed_eq (show Continuous (fun W : Sq I => rep W a) by unfold rep; fun_prop)
      continuous_const)
  have hf : Continuous (fun W => slot A i (rep W b)) :=
    (continuous_slot A i).comp (show Continuous (fun W : Sq I => rep W b) by unfold rep; fun_prop)
  obtain ⟨W,⟨hw,hw'⟩,hmax⟩ := hc.exists_isMaxOn ⟨U,hu,he.symm⟩ hf.continuousOn
  change rep W a = A i at hw'
  refine ⟨W,hw,hw'.symm,?_⟩
  intro k l hkl
  by_cases h : a k = a l
  · apply turn_zero hw hkl _ (slot_symm hs i) b (hb.ne hkl)
    intro t
    have ht := turn_orth hw hkl t
    have hr := rep_pair hw ht hkl (by intro j hj hj'; simp [turn_col,hj,hj']) a
    rw [h,sub_self,zero_smul,sub_eq_zero] at hr
    exact hmax (show turn W k l t ∈ S from ⟨ht,hr.trans hw'⟩)
  · apply turn_zero hw hkl _ (slot_symm hs i) a h
    intro t
    rw [hw',slot_self]
    exact hm _ (turn_orth hw hkl t)

def family (U : I → Sq I) (a : I → I → ℝ) := fun i => rep (U i) (a i)
def Aligned (U : I → Sq I) (A : I → Sq I) := ∀ i k l, k ≠ l →
    slot A i (vecMulVec ((U i).col k) ((U i).col l)) = 0

theorem maximize (U : I → Sq I) (a : I → I → ℝ) (hu : ∀ i, Orth (U i)) :
    ∃ W : I → Sq I, (∀ i, Orth (W i)) ∧ Aligned W (family W a) ∧
      disc (family U a) ≤ disc (family W a) := by
  have hc : IsCompact {V : I → Sq I | ∀ i, Orth (V i)} :=
    isCompact_pi_infinite fun _ => compact_orth I
  have hf : Continuous (fun V => disc (family V a)) :=
    continuous_disc.comp (continuous_pi fun i => by unfold family rep; fun_prop)
  obtain ⟨V,hv,hmax⟩ := hc.exists_isMaxOn ⟨U,hu⟩ hf.continuousOn
  change ∀ i, Orth (V i) at hv
  have hm (i : I) (B : Sq I) (hb : Orth B) :
      slot (family V a) i (rep B (a i)) ≤ disc (family V a) := by
    have h : ∀ j, Orth (update V i B j) := by
      intro j
      by_cases e : j = i
      · simpa [e] using hb
      · simpa [update_of_ne e] using hv j
    rw [slot_eq,show update (family V a) i (rep B (a i)) = family (update V i B) a by
      funext j; by_cases e : j = i
      · simp [e,family]
      · simp [e,family,update_of_ne]]
    exact hmax h
  choose W hw he hd using fun i => choose_basis (family V a) i
    (fun _ => rep_symm _ _) (a i) (V i) (hv i) rfl (hm i)
  have eq : family V a = family W a := funext he
  refine ⟨W,hw,?_,?_⟩
  · rw [← eq]; exact hd
  · rw [← eq]; exact hmax hu

end Mixed
