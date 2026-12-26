module
public import Spine.Projection

public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S T : Finset (I → C)} {A : Finset I} {i j : I} {c : C} {k : ℕ}

def used (S : Finset (I → C)) := univ.biUnion (colors S)
def expense (S : Finset (I → C)) := #S + #(used S)

omit [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C] in
theorem proper_sub (hs : proper S) (ht : T ⊆ S) : proper T :=
  fun _ hx => hs _ (ht hx)

omit [DecidableEq I] [Inhabited C] in
theorem used_mem : c ∈ used S ↔ ∃ i, c ∈ colors S i := by simp [used]
omit [DecidableEq I] [Inhabited C] in
theorem col_sub (S : Finset (I → C)) (i : I) : colors S i ⊆ used S :=
  fun _ h => used_mem.mpr ⟨i,h⟩

omit [DecidableEq I] [Inhabited C] in
theorem used_mono (h : T ⊆ S) : used T ⊆ used S := by
  intro c hc
  obtain ⟨i,hi⟩ := used_mem.mp hc
  exact col_sub S i (colors_mono h i hi)

theorem line_count (i : I) (x : I → C) :
    #(colors (S.filter fun y => hide i y = x) i) = #(S.filter fun y => hide i y = x) := by
  apply card_image_iff.mpr
  intro y hy z hz he
  funext j
  by_cases h : j=i
  · subst j; exact he
  exact hide_iff.mp ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) j h

theorem col_proj (S : Finset (I → C)) (i : I) : #S ≤ #(colors S i) * #(proj S i) := by
  apply card_le_mul_card_image
  intro x _
  rw [← line_count i x]
  exact card_le_card (colors_mono (filter_subset ..) _)

theorem support_min (hk : 0 < Fintype.card I) (hp : proper S) (hs : deficient S) :
    2*Fintype.card I ≤ #(used S) := by
  by_contra! h
  let k := Fintype.card I
  have hb : ∀ i : I, #S ≤ k * #(proj S i) := by
    intro i
    apply card_le_mul_card_image
    intro x hx
    rw [← line_count i x]
    let B := (univ.erase i).image x
    obtain ⟨y,hy,e⟩ := mem_image.mp hx
    have hc : #B = k-1 := by
      have ht : Set.InjOn x ↑(univ.erase i) := by
        intro a ha b hb' hab
        rw [← e] at hab
        exact hp y hy (by simpa [hide,(mem_erase.mp ha).1,(mem_erase.mp hb').1] using hab)
      rw [show #B = #(univ.erase i) from card_image_iff.mpr ht,card_erase_of_mem (mem_univ _),card_univ]
    have hi : B ⊆ used S := by
      intro b hb'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
      exact used_mem.mpr ⟨j,color_iff.mpr ⟨y,hy,by rw [← e]; simp [hide,(mem_erase.mp hj).1]⟩⟩
    have he : colors (S.filter fun z => hide i z = x) i ⊆ used S \ B := by
      intro b hb'
      refine mem_sdiff.mpr ⟨col_sub S i (colors_mono (filter_subset ..) _ hb'),?_⟩
      obtain ⟨z,hz,rfl⟩ := color_iff.mp hb'
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      intro hg
      obtain ⟨j,hj,hj'⟩ := mem_image.mp hg
      have hji := (mem_erase.mp hj).1
      exact hji (hp z hz (by rw [← ez] at hj'; simpa [hide,hji] using hj'))
    apply (card_le_card he).trans
    have := card_sdiff_add_card_eq_card hi
    unfold k at *
    omega
  have hh := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum] at hh
  exact (Nat.mul_lt_mul_of_pos_left hs hk).not_ge hh

omit [Fintype I] [Inhabited C] in
theorem product_le (hs : fixedOff A S) (hb : ∀ i ∈ A, #(colors S i) ≤ k) :
    #S ≤ k^#A := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
    · subst A
      rw [card_empty,pow_zero]
      exact card_le_one.mpr fun x hx y hy => funext fun j => hs x hx y hy j (by simp)
    rw [← slab_sum S i]
    have h := sum_le_card_nsmul (colors S i) (fun c => #(slab S i c)) (k^#(A.erase i))
      (fun c _ => ih _ (erase_ssubset hi) (fixed_slab hs i c) (fun j hj =>
        (card_le_card (colors_mono (slab_sub ..) j)).trans (hb j (mem_erase.mp hj).2)))
    rw [nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans ((Nat.mul_le_mul_right _ (hb i hi)).trans_eq (by
      rw [← pow_succ',card_erase_add_one hi]))

omit [Fintype I] [Inhabited C] in
theorem single_bound (hs : fixedOff A S) (hi : i ∈ A)
    (hb : ∀ j ∈ A, j ≠ i → #(colors S j) ≤ k) :
    #S ≤ #(colors S i)*k^(#A-1) := by
  rw [← slab_sum S i]
  have h := sum_le_card_nsmul (colors S i) (fun c => #(slab S i c)) (k^#(A.erase i))
    (fun c _ => product_le (fixed_slab hs i c) (fun j hj =>
      (card_le_card (colors_mono (slab_sub ..) j)).trans
        (hb j (mem_erase.mp hj).2 (mem_erase.mp hj).1)))
  rwa [nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi] at h

omit [Fintype I] [DecidableEq I] [Inhabited C] in
theorem avoids (hp : proper S) (h : i ≠ j) (c : C) : c ∉ colors (slab S i c) j := by
  intro hc
  obtain ⟨x,hx,e⟩ := color_iff.mp hc
  obtain ⟨hx,hi⟩ := (slab_mem _).mp hx
  exact h (hp _ hx (hi.trans e.symm))

omit [Inhabited C] in
theorem large_box (hk : Fintype.card I = k) (h2 : 2 ≤ k)
    (hp : proper S) (hb : ∀ i, #(colors S i) ≤ k) (h : k^k < #S+k^(k-2)) :
    k^2 ≤ #(used S) := by
  have hpw : k*k^(k-2) = k^(k-1) := by rw [← pow_succ',show k-2+1=k-1 by omega]
  have hpt : k*k^(k-1) = k^k := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hmon : k^(k-2) ≤ k^(k-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have heq : ∀ i, #(colors S i) = k := by
    intro i
    have hh := single_bound (S:=S) (by simp [fixedOff]) (mem_univ i) (k:=k) (fun j _ _ => hb j)
    rw [card_univ,hk] at hh
    have := hb i
    by_contra! he
    have hf := Nat.mul_le_mul_right (k^(k-1)) (show #(colors S i)+1 ≤ k by omega)
    rw [Nat.succ_mul] at hf
    omega
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (colors S) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro c hci hcj
    have hsmall : #(colors (slab S i c) j) < k := by
      rw [← heq j]
      exact card_lt_card ((ssubset_iff_of_subset (colors_mono (slab_sub ..) _)).mpr
        ⟨c,hcj,avoids hp hij c⟩)
    have hsl : #(slab S i c) + k^(k-2) ≤ k^(k-1) := by
      have hh := single_bound (fixed_slab (S:=S) (A:=univ) (by simp [fixedOff]) i c)
        (mem_erase.mpr ⟨hij.symm,mem_univ _⟩) (k:=k) (fun l _ _ =>
          (card_le_card (colors_mono (slab_sub ..) _)).trans (hb _))
      rw [card_erase_of_mem (mem_univ _),card_univ,hk,Nat.sub_sub,show (1:ℕ)+1=2 by rfl] at hh
      have hf := Nat.mul_le_mul_right (k^(k-2)) hsmall
      rw [Nat.succ_mul] at hf
      omega
    have hall : ∀ b, #(slab S i b) ≤ k^(k-1) := by
      intro b
      have g := product_le (fixed_slab (S:=S) (A:=univ) (by simp [fixedOff]) i b)
        (k:=k) (fun l _ => (card_le_card (colors_mono (slab_sub ..) _)).trans (hb _))
      rwa [card_erase_of_mem (mem_univ _),card_univ,hk] at g
    have hg := sum_le_card_nsmul ((colors S i).erase c) (fun b => #(slab S i b)) (k^(k-1))
      (fun b _ => hall b)
    rw [card_erase_of_mem hci,heq,nsmul_eq_mul,Nat.cast_id] at hg
    have ht := sum_erase_add (colors S i) (fun b => #(slab S i b)) hci
    rw [slab_sum] at ht
    have hu := Nat.succ_mul (k-1) (k^(k-1))
    rw [show (k-1).succ=k by omega] at hu
    omega
  rw [used,card_biUnion dis]
  simp_rw [heq]
  rw [sum_const,card_univ,hk,nsmul_eq_mul,Nat.cast_id,sq]
