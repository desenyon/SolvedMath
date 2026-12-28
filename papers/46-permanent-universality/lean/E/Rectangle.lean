module
public import E.Lift

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {M : Mix F} {W : AddSubgroup F}
    {n m k : ℕ}

theorem from_succ {P : ℕ → Prop} (h : ∀ᶠ m : ℕ in atTop, P (m+1)) :
    ∀ᶠ m : ℕ in atTop, P m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  cases m with
  | zero => omega
  | succ m => exact hN m (by omega)

theorem grow (h : Rare M k (pre M W)) : Rare M k W := by
  intro a ha
  let s := M.width (a/2) + 1
  apply from_succ
  filter_upwards [lift_bound h ha s,eventually_ge_atTop s] with m u hm
  intro n d L hL
  let r := Fin.castLEEmb (show s ≤ n by omega)
  apply u n (by omega) L hL _ r
  intro A w
  have v : a/2 ≤ pr (joint (L 0)) (Small W (out A)) := by
    apply w.trans
    exact pr_mono _ fun _ b l => b l l.injective
  have st : LinearSteps (out A) (feat A) :=
    fun i x b c j => minor_update A x i b c j
  obtain ⟨C,_,hC,f,hf⟩ := compress M W _ _ _ (hL 0) st (half_pos ha) v
  have lt : Fintype.card C < Fintype.card (Fin s) := by
    rw [Fintype.card_fin];exact Nat.lt_succ_of_le hC
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => f (r i)) lt
  exact ⟨i,j,r.injective.ne ne,hf _ _ e⟩

theorem rectangle (M : Mix F) (odd : (2:F) ≠ 0) (hk : 0 < k)
    (W : AddSubgroup F) (hw : W ≠ ⊤) : Rare M k W := by
  induction c : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h u ih =>
    by_cases z : W = ⊥
    · subst W
      intro a ha
      filter_upwards [decay M odd hk ha] with m hm
      intro n d L hL
      refine le_trans ?_ (hm d L hL)
      exact pr_mono _ fun _ g r hr => g r hr
    apply grow
    exact ih _ (c ▸ shrink M W hw z) _ (pre_proper M W hw) rfl
