module
public import Spine.Fibers
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S T : Finset (I → C)} {A : Finset I} {i j : I} {c : C} {k : ℕ}

omit [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C] in
theorem fixed_subset (hs : fixedOff A S) (ht : T ⊆ S) : fixedOff A T :=
  fun x hx y hy => hs x (ht hx) y (ht hy)

omit [Inhabited C] [Fintype I] in
theorem fixed_slab (hs : fixedOff A S) (i : I) (c : C) :
    fixedOff (A.erase i) (slab S i c) := by
  intro x hx y hy j hj
  obtain ⟨hx,ex⟩ := (slab_mem _).mp hx
  obtain ⟨hy,ey⟩ := (slab_mem _).mp hy
  by_cases e : j=i
  · subst j; exact ex.trans ey.symm
  exact hs _ hx _ hy _ (fun h => hj (mem_erase.mpr ⟨e,h⟩))

theorem mass_lower (hs : fixedOff A S) : prof #A #S ≤ mass A S := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
    · subst A; simp [prof]
    have hc : 0 < #A := card_pos.mpr ⟨i,hi⟩
    let f : C → ℕ := fun c => #(slab S i c)
    let L := (colors S i).toList
    have hL : L.Nodup := nodup_toList _
    have he : L.toFinset = colors S i := toList_toFinset _
    have hb : ∀ x ∈ L.map f, x ≤ #(proj S i) := by
      intro x hx
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      exact slab_le ..
    have g := layers _ hc _ _ hb
    rw [List.map_map,← List.sum_toFinset _ hL,← List.sum_toFinset _ hL,he] at g
    have hsum : ∑ c ∈ colors S i, f c = #S := slab_sum ..
    rw [hsum] at g
    apply g.trans
    rw [add_comm,← mass_sum hi]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro c _
    have h := ih _ (erase_ssubset hi) (fixed_slab hs i c)
    rwa [card_erase_of_mem hi] at h

theorem mass_full (S : Finset (I → C)) : prof (Fintype.card I) #S ≤ mass univ S := by
  rw [← card_univ]
  exact mass_lower (by intro x _ y _ i hi; exact False.elim (hi (mem_univ i)))

theorem gain_cut (S : Finset (I → C)) (i : I) (c : C) :
    prof (Fintype.card I-1) #(slab S i c) +
      prof (Fintype.card I) (#S-#(slab S i c)) ≤ mass univ S := by
  have h := mass_lower (fixed_slab (A:=univ) (S:=S) (by simp [fixedOff]) i c)
  rw [card_erase_of_mem (mem_univ i),card_univ] at h
  have g := (Nat.add_le_add h (mass_full _)).trans (cut_mass (mem_univ i) S c)
  rwa [card_sdiff_of_subset (slab_sub S i c)] at g

def deficient (S : Finset (I → C)) := mass univ S < #S
def critical (S : Finset (I → C)) := deficient S ∧ ∀ T ⊆ S, #T < #S → mass univ T ≥ #T

theorem minimal (h : deficient S) : ∃ T ⊆ S, critical T := by
  classical
  let R := S.powerset.filter deficient
  have hn : R.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (by rfl),h⟩⟩
  obtain ⟨T,hT,g⟩ := exists_min_image R Finset.card hn
  obtain ⟨hT,hdef⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hT
  refine ⟨T,ht,hdef,?_⟩
  intro U hu hlt
  exact le_of_not_gt fun hbad =>
    hlt.not_ge (g U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans ht),hbad⟩))

theorem size_min (h : deficient S) : threshold (Fintype.card I) ≤ #S := by
  apply threshold_min
  have := mass_full S
  unfold deficient at h
  unfold gain
  omega

theorem size_slab (h : critical S) (hc : c ∈ colors S i) :
    threshold (Fintype.card I-1) ≤ #(slab S i c) := by
  have hp := slab_pos hc
  have he := card_sdiff_add_card_eq_card (slab_sub S i c)
  have hh := h.2 _ sdiff_subset (show #(S \ slab S i c) < #S by omega)
  have hb := (cut_mass (mem_univ i) S c).trans_lt h.1
  have hl := mass_lower (fixed_slab (A:=univ) (S:=S) (by simp [fixedOff]) i c)
  rw [card_erase_of_mem (mem_univ i),card_univ] at hl
  apply threshold_min
  unfold gain; omega

theorem double_cut (h : deficient S) (i j : I) (c b : C)
    (hs : Fintype.card I = k+1) :
    0 < gain k #(slab S i c) + gain k #(slab (S \ slab S i c) j b) +
      gain (k+1) (#S-#(slab S i c)-#(slab (S \ slab S i c) j b)) := by
  have hl := mass_lower (fixed_slab (A:=univ) (S:=S) (by simp [fixedOff]) i c)
  rw [card_erase_of_mem (mem_univ i),card_univ,hs,Nat.add_sub_cancel] at hl
  have hg := gain_cut (S \ slab S i c) j b
  rw [hs,Nat.add_sub_cancel,card_sdiff_of_subset (slab_sub ..)] at hg
  have hh := (Nat.add_le_add hl hg).trans_lt ((cut_mass (mem_univ i) S c).trans_lt h)
  have h1 := card_le_card (slab_sub S i c)
  have h2 := card_le_card (slab_sub (S \ slab S i c) j b)
  rw [card_sdiff_of_subset (slab_sub ..)] at h2
  unfold gain
  omega
