module
public import Spine.Rate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S T : Finset (I → C)} {A : Finset I} {i j : I} {c : C}

def hide (i : I) (x : I → C) := Function.update x i default
def proj (S : Finset (I → C)) (i : I) := S.image (hide i)
def slab (S : Finset (I → C)) (i : I) (c : C) := S.filter fun x => x i = c
def colors (S : Finset (I → C)) (i : I) := S.image fun x => x i
def mass (A : Finset I) (S : Finset (I → C)) := ∑ i ∈ A, #(proj S i)
def fixedOff (A : Finset I) (S : Finset (I → C)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ∉ A, x i = y i
def proper (S : Finset (I → C)) := ∀ x ∈ S, Function.Injective x

omit [Fintype I] [DecidableEq C] in
theorem hide_iff {x y : I → C} : hide i x = hide i y ↔ ∀ j, j ≠ i → x j = y j := by
  constructor
  · intro h j hj
    simpa [hide,hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j=i
    · simp [hide,hj]
    · simp [hide,hj,h j hj]

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem slab_mem (x : I → C) : x ∈ slab S i c ↔ x ∈ S ∧ x i = c := mem_filter

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem slab_sub (S : Finset (I → C)) (i : I) (c : C) : slab S i c ⊆ S :=
  filter_subset ..

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem color_iff : c ∈ colors S i ↔ ∃ x ∈ S, x i = c := mem_image

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem slab_pos (hc : c ∈ colors S i) : 0 < #(slab S i c) := by
  obtain ⟨x,hx,he⟩ := color_iff.mp hc
  exact card_pos.mpr ⟨x,(slab_mem x).mpr ⟨hx,he⟩⟩

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem slab_sum (S : Finset (I → C)) (i : I) :
    ∑ c ∈ colors S i, #(slab S i c) = #S :=
  (card_eq_sum_card_fiberwise (f:=fun x : I → C => x i)
    (s:=S) (t:=colors S i) (fun x hx => color_iff.mpr ⟨x,hx,rfl⟩)).symm

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem colors_mono (h : T ⊆ S) (i : I) : colors T i ⊆ colors S i := image_mono _ h

theorem proj_mono (h : T ⊆ S) (i : I) : proj T i ⊆ proj S i := image_mono _ h

theorem slab_proj (S : Finset (I → C)) (i : I) (c : C) :
    #(proj (slab S i c) i) = #(slab S i c) := by
  apply card_image_iff.mpr
  intro x hx y hy hxy
  funext j
  by_cases hj : j=i
  · subst j; exact ((slab_mem _).mp hx).2.trans ((slab_mem _).mp hy).2.symm
  · exact (hide_iff.mp hxy) _ hj

theorem slab_le (S : Finset (I → C)) (i : I) (c : C) :
    #(slab S i c) ≤ #(proj S i) :=
  (slab_proj S i c).ge.trans (card_le_card (proj_mono (slab_sub S i c) i))

theorem proj_sum (hij : i ≠ j) (S : Finset (I → C)) :
    ∑ c ∈ colors S i, #(proj (slab S i c) j) = #(proj S j) := by
  have h : ∀ c, proj (slab S i c) j = slab (proj S j) i c := by
    intro c
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,he⟩ := (slab_mem _).mp hx
      exact (slab_mem _).mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,by simp [hide,hij,he]⟩
    · intro hz
      obtain ⟨hz,he⟩ := (slab_mem _).mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x,(slab_mem _).mpr ⟨hx,by simpa [hide,hij] using he⟩,rfl⟩
  simp_rw [h]
  symm
  apply card_eq_sum_card_fiberwise (f:=fun x : I → C => x i)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact color_iff.mpr ⟨x,hx,by simp [hide,hij]⟩

theorem mass_sum (hi : i ∈ A) (S : Finset (I → C)) :
    ∑ c ∈ colors S i, mass (A.erase i) (slab S i c) + #(proj S i) = mass A S := by
  unfold mass
  rw [sum_comm,← sum_erase_add A (fun j => #(proj S j)) hi]
  congr 1
  exact sum_congr rfl fun j hj => proj_sum (mem_erase.mp hj).1.symm S

theorem cut_mass (hi : i ∈ A) (S : Finset (I → C)) (c : C) :
    mass (A.erase i) (slab S i c) + mass A (S \ slab S i c) ≤ mass A S := by
  let T := S \ slab S i c
  unfold mass
  rw [← sum_erase_add A (fun j => #(proj T j)) hi,
    ← sum_erase_add A (fun j => #(proj S j)) hi,← add_assoc,← sum_add_distrib]
  apply Nat.add_le_add _ (card_le_card (proj_mono sdiff_subset i))
  apply sum_le_sum
  intro j hj
  have dis : Disjoint (proj (slab S i c) j) (proj T j) := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
    exact hne ((slab_mem _).mpr ⟨hy,(hide_iff.mp he i (mem_erase.mp hj).1.symm).trans
      ((slab_mem _).mp hx).2⟩)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (proj_mono (slab_sub ..) _) (proj_mono sdiff_subset _))
