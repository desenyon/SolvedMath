module
public import Spine.Four

@[expose] public section
namespace Spine
open Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Inhabited C]
  {S : Finset (I → C)} {i : I} {c : C} {k d : ℕ}

def price (k : ℕ) := threshold k + if k ≤ 2 then k^2+1 else k^2

theorem two_cost (hk : Fintype.card I=2) (hs : critical S) (hp : proper S)
    (hn : #S=6) : 5 ≤ #(used S) := by
  obtain ⟨i,c,hi,hc,_⟩ := get_min hs.1 (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(univ.erase i) by
    rw [card_erase_of_mem (mem_univ i),card_univ,hk]; decide)
  have hij := (mem_erase.mp hj).1.symm
  have hsmall : ∀ b ∈ colors S i, 2 ≤ #(slab S i b) := by
    intro b hb; have h := size_slab hs hb
    rwa [hk,show threshold (2-1)=2 by decide] at h
  have hbound : ∀ b ∈ colors S i, 2 ≤ #(colors (slab S i b) j) := by
    intro b hb
    have g := single_bound (fixed_slab (S:=S) (A:=univ) (by simp [fixedOff]) i b)
      hj (k:=#S) (fun l _ _ => card_image_le.trans (card_le_card (slab_sub S i b)))
    rw [card_erase_of_mem (mem_univ _),card_univ,hk,show 2-1-1=0 by decide,pow_zero,mul_one] at g
    exact (hsmall b hb).trans g
  have hi' : 3 ≤ #(colors S i) := by unfold expanded at hi; omega
  have hj' := (hbound c hc).trans (card_le_card (colors_mono (slab_sub ..) _))
  have hua : #(colors S i)+#(colors S j) ≤ mass univ S := by
    have pr : ∀ u v : I, u ≠ v → #(colors S u) ≤ #(proj S v) := by
      intro u v huv
      have he : colors S u ⊆ colors (proj S v) u := by
        intro b hb
        obtain ⟨x,hx,rfl⟩ := color_iff.mp hb
        exact color_iff.mpr ⟨hide v x,mem_image_of_mem _ hx,by simp [hide,huv]⟩
      exact (card_le_card he).trans card_image_le
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun v => #(proj S v))
      (subset_univ ({j,i} : Finset I)) (by intros; omega)
    rw [sum_pair hij.symm] at h
    exact (Nat.add_le_add (pr i j hij) (pr j i hij.symm)).trans h
  have hl : mass univ S < #S := hs.1
  have hdis : Disjoint (colors S i) (colors S j) := by
    apply disjoint_left.mpr
    intro b hb hb'
    have h := card_lt_card ((ssubset_iff_of_subset
      (colors_mono (slab_sub S i b) j)).mpr ⟨b,hb',avoids hp hij b⟩)
    have := hbound b hb; omega
  have hh := card_le_card (union_subset (col_sub S i) (col_sub S j))
  rw [card_union_of_disjoint hdis] at hh
  omega

theorem spine_cost (hk : Fintype.card I=d+1) (hd : 2 ≤ d) (hs : critical S)
    (hp : proper S) (e : ℕ) (he : #S=threshold (d+1)+e)
    (hcost : expense S < threshold (d+1)+(d+1)^2) : False := by
  unfold expense at hcost
  have hsup := support_min (by omega) hp hs.1
  have hd' : e < d^2 := by rw [add_sq] at hcost; nlinarith
  obtain ⟨i,c,hmin⟩ := get_min hs.1 (by omega)
  have hl := size_slab hs hmin.2.1
  rw [hk,Nat.add_sub_cancel] at hl
  have hi : d+2 ≤ #(colors S i) := by have := hmin.1; unfold expanded at this; omega
  have hu := (Nat.mul_le_mul_right _ hi).trans ((avg_min (hmin.2.2 i hmin.1)).trans_eq he)
  have hbad := (gain_cut S i c).trans_lt hs.1
  rw [hk,Nat.add_sub_cancel,he] at hbad
  have hg : 0 < gain d #(slab S i c) + gain (d+1) (threshold (d+1)+e-#(slab S i c)) := by
    have := card_le_card (slab_sub S i c)
    unfold gain; omega
  rcases scalar hd hd' hl hu hg with ⟨rfl,h1,h2⟩|⟨h1,h2⟩
  · apply four_absurd _ hmin.1 hmin.2.1
    rw [show threshold (3+1) = 289 by decide] at he hcost
    exact ⟨hk,hs,hp,by omega,by omega,by omega,
      fun j hj b hb => h2.trans (hmin.2.2 j hj b hb)⟩
  let R := S \ slab S i c
  have hr : #R = threshold (d+1)+e-#(slab S i c) := by
    rw [card_sdiff_of_subset (slab_sub ..),he]
  have hn : ∀ j, #(colors R j) ≤ d+1 := by
    intro j
    by_contra! hj
    have hj' : expanded S j := by
      unfold expanded
      rw [hk]
      exact hj.trans_le (card_le_card (colors_mono sdiff_subset j))
    obtain ⟨b,hb,hb'⟩ := exists_min_image (colors R j) (fun b => #(slab R j b))
      (card_pos.mp (by omega))
    have hm := (hmin.2.2 j hj' b (colors_mono sdiff_subset j hb)).trans (half hs i c j b hb)
    have ha := (Nat.mul_le_mul_right _ hj).trans ((avg_min hb').trans_eq hr)
    apply h2 #(slab R j b)
    refine ⟨hm,ha,?_⟩
    have H := double_cut hs.1 i j c b hk
    rwa [he] at H
  have hR := large_box hk (by omega) (proper_sub hp (show R ⊆ S from sdiff_subset)) hn
    (by rw [hr,show d+1-2=d-1 by omega]; exact h1)
  have := hR.trans (card_le_card (used_mono (show R ⊆ S from sdiff_subset)))
  omega

theorem lower_cost (hk : 0 < Fintype.card I) (hs : deficient S) (hp : proper S) :
    price (Fintype.card I) ≤ expense S := by
  obtain ⟨T,ht,hc⟩ := minimal hs
  have hg := proper_sub hp ht
  have hn := size_min hc.1
  have hsup := support_min hk hg hc.1
  suffices h : price (Fintype.card I) ≤ expense T from
    h.trans (Nat.add_le_add (card_le_card ht) (card_le_card (used_mono ht)))
  unfold expense
  by_cases h1 : Fintype.card I=1
  · rw [h1,show price 1=4 by decide]
    rw [h1,show threshold 1=2 by decide] at hn; omega
  by_cases h2 : Fintype.card I=2
  · rw [h2,show price 2=11 by decide]
    rw [h2,show threshold 2=6 by decide] at hn
    by_cases h : #T=6
    · have := two_cost h2 hc hg h; omega
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hn
  rw [hd] at he ⊢
  unfold price
  rw [ite_eq_right (by omega)]
  exact le_of_not_gt (spine_cost hd (by omega) hc hg e he)
