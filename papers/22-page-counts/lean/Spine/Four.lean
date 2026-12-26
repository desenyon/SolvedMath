module
public import Spine.Minimum

@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S T : Finset (I → C)} {A : Finset I} {i j : I} {c b : C} {k : ℕ}

omit [DecidableEq I] [Inhabited C] in
theorem color_upper (hi : expanded S i) (n : ℕ)
    (hl : ∀ j, expanded S j → ∀ b ∈ colors S j, n ≤ #(slab S j b))
    (b : C) (hb : b ∈ colors S i) :
    #(slab S i b) + Fintype.card I * n ≤ #S := by
  have h := sum_le_sum (s:=(colors S i).erase b) (fun a ha => hl i hi a (mem_erase.mp ha).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hb] at h
  have g := sum_erase_add (colors S i) (fun a => #(slab S i a)) hb
  rw [slab_sum] at g
  have h1 := Nat.mul_le_mul_right n (show Fintype.card I ≤ #(colors S i)-1 by unfold expanded at hi; omega)
  omega

def fourCase (S : Finset (I → C)) :=
  Fintype.card I = 4 ∧ critical S ∧ proper S ∧ #S ≤ 297 ∧ 289 ≤ #S ∧ #(used S) ≤ 10 ∧
    ∀ i, expanded S i → ∀ c ∈ colors S i, 54 ≤ #(slab S i c)

theorem five_colors (h : fourCase S) (i : I) : #(colors S i) ≤ 5 := by
  obtain ⟨hk,_,_,hu,_,_,hl⟩ := h
  by_cases hi : expanded S i
  · have := avg_min (hl i hi); omega
  · unfold expanded at hi; omega

theorem four_cost (h : fourCase S) (hi : expanded S i) : #(proj S i) ≤ 64 := by
  obtain ⟨hk,hs,_,hu,_,_,hl⟩ := h
  have hnum := avg_min (hl i hi)
  have hh : ∀ c ∈ colors S i, #(slab S i c) + 80 ≤
      3 * mass (univ.erase i) (slab S i c) := by
    intro c hc
    have g := color_upper hi 54 hl c hc
    rw [hk] at g
    have hh := fourth_slice (hl i hi c hc) (by omega)
    have ht := mass_lower (fixed_slab (A:=univ) (S:=S) (by simp [fixedOff]) i c)
    rw [card_erase_of_mem (mem_univ i),card_univ,hk,show 4-1=3 by rfl] at ht
    unfold gain at hh; omega
  have hsum := sum_le_sum hh
  rw [sum_add_distrib,slab_sum,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at hsum
  have g := (mass_sum (mem_univ i) S).trans_lt hs.1
  unfold expanded at hi
  omega

theorem no_shared (h : fourCase S) (hi : expanded S i) (hc : c ∈ colors S i)
    (hij : i ≠ j) (hj : 54 ≤ #(slab S j c)) : False := by
  have g := four_cost h hi
  have he := h.2.2.2.2.2.2 i hi c hc
  have hd : Disjoint (proj (slab S i c) i) (proj (slab S j c) i) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hy
    obtain ⟨hx,hx'⟩ := (slab_mem _).mp hx
    exact hij (h.2.2.1 _ hx
      (hx'.trans (((slab_mem _).mp hy).2.symm.trans (hide_iff.mp e j hij.symm))))
  have hh := card_le_card (union_subset (proj_mono (slab_sub S i c) i)
    (proj_mono (slab_sub S j c) i))
  rw [card_union_of_disjoint hd,slab_proj] at hh
  have hl := (col_proj (slab S j c) i).trans (Nat.mul_le_mul_right _
    ((card_le_card (colors_mono (slab_sub S j c) i)).trans (five_colors h i)))
  omega

theorem sole (h : fourCase S) (hi : expanded S i) (hij : i ≠ j) :
    #(colors S j) ≤ 4 := by
  by_contra! he
  have hj : expanded S j := by unfold expanded; rw [h.1]; exact he
  have hd : Disjoint (colors S i) (colors S j) :=
    disjoint_left.mpr fun c hc hd => no_shared h hi hc hij (h.2.2.2.2.2.2 j hj c hd)
  have hcov : colors S i ∪ colors S j = used S := by
    apply eq_of_subset_of_card_le (union_subset (col_sub S i) (col_sub S j))
    rw [card_union_of_disjoint hd]
    have := h.2.2.2.2.2.1
    have := h.1
    unfold expanded at hi
    omega
  have hx : ∃ l : I, l ≠ i ∧ l ≠ j := by
    by_contra! hn
    have hh : (univ : Finset I) ⊆ {i,j} := by
      intro l _
      simp
      exact or_iff_not_imp_left.mpr (hn l)
    have hg := card_le_card hh
    rw [card_univ,h.1] at hg
    have := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at this
    omega
  obtain ⟨l,hli,hlj⟩ := hx
  have hmax : ∃ b ∈ colors S l, 54 ≤ #(slab S l b) := by
    by_contra! hn
    have hh := sum_le_card_nsmul (colors S l) (fun c => #(slab S l c)) 54
      (fun c hc => (hn c hc).le)
    rw [slab_sum,nsmul_eq_mul,Nat.cast_id] at hh
    have := five_colors h l
    have := h.2.2.2.2.1
    omega
  obtain ⟨b,hb,hf⟩ := hmax
  have hb' := col_sub S l hb
  rw [← hcov] at hb'
  rcases mem_union.mp hb' with hbi|hbj
  · exact no_shared h hi hbi hli.symm hf
  · exact no_shared h hj hbj hlj.symm hf

omit [Inhabited C] [Fintype I] in
theorem two_bound (ha : #A = 2) (hp : proper S) (hf : fixedOff A S)
    {U : Finset C} (hu : #U ≤ 4) (hc : ∀ i ∈ A, colors S i ⊆ U) :
    #S ≤ 12 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #A by omega)
  have h : ∀ c ∈ colors S i, #(slab S i c) ≤ 3 := by
    intro c hci
    have hh : ∀ j ∈ A.erase i, #(colors (slab S i c) j) ≤ 3 := by
      intro j hj
      have he : colors (slab S i c) j ⊆ U.erase c := by
        apply subset_erase.mpr
        exact ⟨(colors_mono (slab_sub ..) _).trans (hc j (mem_erase.mp hj).2),
          avoids hp (mem_erase.mp hj).1.symm c⟩
      have g := card_le_card he
      rw [card_erase_of_mem (hc i hi hci)] at g; omega
    have g := product_le (fixed_slab hf i c) hh
    rwa [card_erase_of_mem hi,ha,show (3:ℕ)^(2-1)=3 by decide] at g
  have g := sum_le_card_nsmul _ _ _ h
  rw [slab_sum,nsmul_eq_mul,Nat.cast_id] at g
  have := (card_le_card (hc i hi)).trans hu; omega

theorem four_absurd (h : fourCase S) (hi : expanded S i) (hci : c ∈ colors S i) : False := by
  have hk := h.1
  have hp := h.2.2.1
  have hl := h.2.2.2.2.2.2
  have ha : ∀ j, i ≠ j → colors S j ⊆ used S \ colors S i := by
    intro j hij b hb
    refine mem_sdiff.mpr ⟨col_sub S j hb,?_⟩
    intro hbi
    have hj : #(colors (slab S i b) j) < 4 := by
      apply lt_of_lt_of_le _ (sole h hi hij)
      exact card_lt_card ((ssubset_iff_of_subset (colors_mono (slab_sub ..) j)).mpr
        ⟨b,hb,avoids hp hij b⟩)
    have hh := single_bound (fixed_slab (S:=S) (A:=univ) (by simp [fixedOff]) i b)
      (mem_erase.mpr ⟨hij.symm,mem_univ j⟩) (k:=4) (fun l hli _ =>
        (card_le_card (colors_mono (slab_sub ..) _)).trans (sole h hi (mem_erase.mp hli).1.symm))
    rw [card_erase_of_mem (mem_univ _),card_univ,hk] at hh
    have := hl i hi b hbi
    omega
  let U := used S \ colors S i
  have hu : #U ≤ 5 := by
    have ht := card_sdiff_add_card_eq_card (col_sub S i)
    have := h.2.2.2.2.2.1
    unfold U; unfold expanded at hi
    omega
  have he : #(univ.erase i) = 3 := by rw [card_erase_of_mem (mem_univ i),card_univ,hk]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(univ.erase i) by omega)
  have hij := (mem_erase.mp hj).1.symm
  have hes : ∀ b ∈ colors (slab S i c) j, #(slab (slab S i c) j b) ≤ 12 := by
    intro b hb
    have hb' := ha j hij (colors_mono (slab_sub ..) _ hb)
    apply two_bound (A:=(univ.erase i).erase j) (U:=U.erase b)
    · rw [card_erase_of_mem hj,he]
    · exact proper_sub hp ((slab_sub ..).trans (slab_sub ..))
    · exact fixed_slab (fixed_slab (by simp [fixedOff]) i c) j b
    · rw [card_erase_of_mem hb']; unfold U at hu; omega
    · intro l hli
      obtain ⟨hlj,hl⟩ := mem_erase.mp hli
      apply subset_erase.mpr
      exact ⟨(colors_mono ((slab_sub ..).trans (slab_sub ..)) _).trans (ha _ (mem_erase.mp hl).1.symm),
        avoids (proper_sub hp (slab_sub ..)) hlj.symm b⟩
  have g := sum_le_card_nsmul _ _ _ hes
  rw [slab_sum,nsmul_eq_mul,Nat.cast_id] at g
  have := (card_le_card (colors_mono (slab_sub S i c) j)).trans (sole h hi hij)
  have := hl i hi c hci
  omega
