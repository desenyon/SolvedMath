module
public import Spine.Colors
public import Spine.Exceptions

@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S T : Finset (I → C)} {i j : I} {c b : C} {k : ℕ}

theorem neighbor (hs : critical S) {x : I → C} (hx : x ∈ S) (i : I) :
    ∃ y ∈ S, x i ≠ y i ∧ hide i x = hide i y := by
  by_contra! hn
  have hl : #(proj (S.erase x) i) < #(proj S i) := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (proj_mono (erase_subset ..) _)).mpr
    refine ⟨hide i x,mem_image_of_mem _ hx,?_⟩
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    obtain ⟨hxy,hy⟩ := mem_erase.mp hy
    apply hxy
    funext j
    by_cases hj : j=i
    · subst j; exact (not_ne_iff.mp (fun h => hn y hy h he.symm)).symm
    exact hide_iff.mp he _ hj
  have hlt : mass univ (S.erase x) < mass univ S :=
    sum_lt_sum (fun j _ => card_le_card (proj_mono (erase_subset ..) j)) ⟨i,mem_univ _,hl⟩
  have h := hs.2 _ (erase_subset x S) (card_lt_card (erase_ssubset hx))
  have : mass univ S < #S := hs.1
  rw [card_erase_of_mem hx] at h
  omega


theorem half (hs : critical S) (i : I) (c : C) (j : I) (b : C)
    (hb : b ∈ colors (S \ slab S i c) j) :
    #(slab S j b) ≤ 2*#(slab (S \ slab S i c) j b) := by
  by_cases hij : j=i
  · subst j
    obtain ⟨x,hx,e⟩ := color_iff.mp hb
    obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
    have hbc : b ≠ c := by intro h; exact hne ((slab_mem x).mpr ⟨hx,e.trans h⟩)
    have h : slab S i b ⊆ slab (S \ slab S i c) i b := by
      intro y hy
      obtain ⟨hy,he⟩ := (slab_mem _).mp hy
      exact (slab_mem _).mpr ⟨mem_sdiff.mpr ⟨hy,fun t =>
        hbc (he.symm.trans ((slab_mem _).mp t).2)⟩,he⟩
    have := card_le_card h; omega
  let T := slab (slab S j b) i c
  let U := slab (S \ slab S i c) j b
  have he : slab S j b ⊆ T ∪ U := by
    intro x hx
    by_cases g : x i=c
    · exact mem_union_left _ ((slab_mem _).mpr ⟨hx,g⟩)
    obtain ⟨hx,e⟩ := (slab_mem _).mp hx
    exact mem_union_right _ ((slab_mem _).mpr ⟨mem_sdiff.mpr
      ⟨hx,fun t => g ((slab_mem _).mp t).2⟩,e⟩)
  have hl : proj T i ⊆ proj U i := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,he⟩ := (slab_mem _).mp hx
    obtain ⟨hx,hb'⟩ := (slab_mem _).mp hx
    obtain ⟨y,hy,hne,hxy⟩ := neighbor hs hx i
    refine mem_image.mpr ⟨y,(slab_mem _).mpr ⟨mem_sdiff.mpr ⟨hy,?_⟩,?_⟩,hxy.symm⟩
    · intro hy'
      exact hne (he.trans ((slab_mem _).mp hy').2.symm)
    · exact (hide_iff.mp hxy _ hij).symm.trans hb'
  have hl' := (card_le_card hl).trans (show #(proj U i) ≤ #U from card_image_le)
  rw [show #(proj T i) = #T from slab_proj ..] at hl'
  have g := (card_le_card he).trans (card_union_le T U)
  change _ ≤ 2*#U
  omega

def expanded (S : Finset (I → C)) (i : I) := Fintype.card I < #(colors S i)
def smallest (S : Finset (I → C)) (i : I) (c : C) :=
  expanded S i ∧ c ∈ colors S i ∧
    ∀ j, expanded S j → ∀ b ∈ colors S j, #(slab S i c) ≤ #(slab S j b)

omit [Fintype I] [Inhabited C] [DecidableEq I] in
theorem avg_min {n : ℕ} (h : ∀ b ∈ colors S i, n ≤ #(slab S i b)) :
    #(colors S i)*n ≤ #S := by
  have g := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul,Nat.cast_id,slab_sum] at g

theorem get_min (h : deficient S) (hk : 0 < Fintype.card I) :
    ∃ i c, smallest S i c := by
  classical
  have hg : ∃ i, expanded S i := by
    by_contra! hne
    have u := product_le (S:=S) (A:=univ) (by simp [fixedOff]) (k:=Fintype.card I)
      (fun i _ => le_of_not_gt (hne i))
    rw [card_univ] at u
    have hh := gain_cube hk u
    have := (mass_full S).trans_lt h
    unfold gain at hh; omega
  let L := (univ.filter (expanded S)).sigma (colors S)
  have hn : L.Nonempty := by
    obtain ⟨i,hi⟩ := hg
    obtain ⟨c,hc⟩ := card_pos.mp (hk.trans hi)
    exact ⟨⟨i,c⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ i,hi⟩,hc⟩⟩
  obtain ⟨⟨i,c⟩,ha,hb⟩ := exists_min_image L (fun p => #(slab S p.1 p.2)) hn
  obtain ⟨hi,hc⟩ := mem_sigma.mp ha
  refine ⟨i,c,(mem_filter.mp hi).2,hc,?_⟩
  intro j hj b hb'
  exact hb ⟨j,b⟩ (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,hb'⟩)
