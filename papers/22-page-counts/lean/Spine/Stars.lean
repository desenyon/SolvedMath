module
public import Spine.Game
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Spine
open Finset
variable {C : Type} [Inhabited C] [DecidableEq C] {k : ℕ}
  {T U S : Family C k}

def line (S : Family C k) (x : Fin k → C) (i : Fin k) :=
  S.filter fun y => hide i y = hide i x

def starSet (S : Family C k) (x : Fin k → C) :=
  univ.biUnion fun i => (line S x i).erase x

theorem star_cap {d : ℕ} {x : Fin k → C}
    (h : ∀ i, #((line S x i).erase x) ≤ d) :
    #(starSet S x) ≤ k*d := by
  simpa [starSet] using card_biUnion_le_card_mul univ (fun i => (line S x i).erase x) d
    (fun i _ => h i)

theorem star_count {x : Fin k → C} (hx : x ∈ S) :
    #(starSet S x) + k = ∑ i, #(line S x i) := by
  have h : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => (line S x i).erase x) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨hne,ha⟩ := mem_erase.mp hy
    have hb := (mem_erase.mp hz).2
    apply hne
    funext l
    by_cases e : l = i
    · subst l; exact hide_iff.mp (mem_filter.mp hb).2 _ hij
    exact hide_iff.mp (mem_filter.mp ha).2 _ e
  rw [starSet,card_biUnion h]
  have hk : k = ∑ _ : Fin k, (1 : ℕ) := by simp
  conv_lhs => rhs; rw [hk]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact card_erase_add_one (mem_filter.mpr ⟨hx,rfl⟩)

theorem line_sum (S : Family C k) (i : Fin k) :
    2*k*#S ≤ (∑ x ∈ S, #(line S x i)) + #(proj S i) * k^2 := by
  let f := fun z => #(S.filter fun y => hide i y = z)
  have hm : ∀ x ∈ S, hide i x ∈ proj S i := fun x hx => mem_image_of_mem _ hx
  have h1 : (∑ z ∈ proj S i, f z) = #S := by
    exact (card_eq_sum_card_fiberwise hm).symm
  have h2 : (∑ z ∈ proj S i, f z ^ 2) = ∑ x ∈ S, #(line S x i) := by
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro z _
    calc
      _ = ∑ _ ∈ S.filter (fun y => hide i y = z), f z := by
        rw [sum_const,smul_eq_mul,pow_two]
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        simp only [line,(mem_filter.mp hx).2,f]
  rw [← h2,← h1,Finset.mul_sum,← smul_eq_mul #(proj S i),← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  zify; nlinarith [sq_nonneg ((k:ℤ) - f z)]

theorem many_neighbors (S : Family C k) :
    2*k^2*#S ≤ (∑ x ∈ S, #(starSet S x)) + k*#S + mass univ S * k^2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => line_sum S i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← sum_mul,
    sum_comm] at h
  have e : (∑ x ∈ S, ∑ i, #(line S x i)) =
      (∑ x ∈ S, #(starSet S x)) + k*#S := by
    rw [mul_comm k,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun x hx => (star_count hx).symm
  rw [e] at h
  rw [show 2*k^2*#S = k*(2*k*#S) by ring]
  exact h

theorem more_cube (hk : 0 < k) (h : deficient T) : k^k < #T := by
  by_contra! he
  have ht := gain_cube hk he
  have hm := mass_full T
  rw [Fintype.card_fin] at hm
  unfold deficient at h
  unfold gain at ht
  omega

theorem dense_star (hk : 0 < k) (h : deficient T) {t : ℝ} (_ht : 0 < t) (hu : t < 1)
    (hkt : 1 ≤ t*k) (hs : S ⊆ T) (hl : (1-t)*#T ≤ (#S:ℝ)) :
    ∃ x ∈ S, (1-3*t)*k^2 ≤ (#(starSet S x):ℝ) := by
  have hm : (mass univ S:ℝ) < #T := by
    exact_mod_cast (show mass univ S < #T from lt_of_le_of_lt
      (sum_le_sum (fun i _ => card_le_card (proj_mono hs i))) h)
  have hn : (0:ℝ) < #T := lt_of_le_of_lt (by positivity) hm
  have hp : (0:ℝ) < #S := lt_of_lt_of_le (by exact mul_pos (by linarith) hn) hl
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun y => #(starSet S y))
    (card_pos.mp (by exact_mod_cast hp))
  refine ⟨x,hx,?_⟩
  have hd : (2:ℝ)*k^2*#S ≤ (#S:ℝ)*#(starSet S x) + k*(#S:ℝ) +
      (mass univ S:ℝ)*k^2 := by
    have hc := sum_le_card_nsmul S _ _ hmax
    rw [smul_eq_mul] at hc
    exact_mod_cast (many_neighbors S).trans
      (Nat.add_le_add_right (Nat.add_le_add_right hc _) _)
  have hs' : (#S : ℝ) ≤ #T := by exact_mod_cast card_le_card hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : (1-3*t)*k^2*(#T:ℝ) ≤ (#T:ℝ)*#(starSet S x) := by
    linarith only [hd,mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2*k^2 by positivity),
      mul_le_mul_of_nonneg_right hs' (show (0:ℝ) ≤ #(starSet S x) by positivity),
      mul_le_mul_of_nonneg_left hs' hk'.le,
      mul_le_mul_of_nonneg_right hkt (show (0:ℝ) ≤ k*#T by positivity),
      mul_le_mul_of_nonneg_right hm.le (show (0:ℝ) ≤ k^2 by positivity)]
  rw [mul_comm (#T:ℝ)] at hh
  exact le_of_mul_le_mul_right hh hn

def zone (U : Family C k) {m : ℕ} (a : Fin m → Fin k → C) :=
  univ.biUnion fun j => if a j ∈ U then starSet U (a j) else ∅

theorem zone_cap {d m : ℕ} (a : Fin m → Fin k → C) (h : ∀ x ∈ U, #(starSet U x) ≤ k*d) :
    #(zone U a) ≤ m*(k*d) := by
  unfold zone
  conv_rhs => rw [← Fintype.card_fin m,← card_univ]
  apply card_biUnion_le_card_mul
  intro i _; split
  · exact h _ ‹_›
  simp

theorem zones {d m : ℕ} (hk : 0 < k) (h : deficient T) (hsub : T ⊆ U)
    (hc : ∀ x ∈ U, #(starSet U x) ≤ k*d) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hkt : 1 ≤ t*k) (hb : (m:ℝ)*(k*d) ≤ t*(k:ℝ)^k) :
    ∃ a : Fin m → Fin k → C, m*((1-3*t)*k^2) ≤ (#(T ∩ zone U a):ℝ) := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    push_cast at hb
    obtain ⟨a,ha⟩ := ih (by linarith [show (0:ℝ) ≤ k*d by positivity])
    let A := zone U a
    have hA : (#A:ℝ) ≤ (m:ℝ)*(k*d) := by exact_mod_cast zone_cap a hc
    have hT : (k:ℝ)^k < (#T:ℝ) := by exact_mod_cast more_cube hk h
    have he : #T ≤ #(T \ A) + #A := by
      simpa using card_le_card
        (show T ⊆ (T \ A) ∪ A by simp) |>.trans (card_union_le ..)
    have he' : (#T:ℝ) ≤ (#(T \ A):ℝ) + #A := by exact_mod_cast he
    obtain ⟨x,hx,hdeg⟩ := dense_star hk h ht hu hkt (sdiff_subset (s:=T) (t:=A))
      (by linarith [mul_le_mul_of_nonneg_left hT.le ht.le,show (0:ℝ) ≤ k*d by positivity])
    let b := front x a
    refine ⟨b,?_⟩
    have hs : (T ∩ A) ∪ starSet (T \ A) x ⊆ T ∩ zone U b := by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨hz,ha⟩ := mem_inter.mp hz
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
        exact mem_inter.mpr ⟨hz,mem_biUnion.mpr ⟨i.succ,mem_univ _,by simpa [b]⟩⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
      obtain ⟨hne,hz⟩ := mem_erase.mp hi
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      have hz' := (mem_sdiff.mp hz).1
      refine mem_inter.mpr ⟨hz',mem_biUnion.mpr ⟨0,mem_univ _,?_⟩⟩
      rw [show b 0 = x by simp [b], ite_eq_left (hsub (mem_sdiff.mp hx).1)]
      apply mem_biUnion.mpr; refine ⟨i,mem_univ _,?_⟩
      apply mem_erase.mpr; exact ⟨hne,by apply mem_filter.mpr; exact ⟨hsub hz',he⟩⟩
    have hd : Disjoint (T ∩ A) (starSet (T \ A) x) := by
      apply disjoint_left.mpr
      intro z h1 h2
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h2
      exact (mem_sdiff.mp (mem_filter.mp (mem_erase.mp hi).2).1).2 (mem_inter.mp h1).2
    have hi := card_le_card hs
    rw [card_union_of_disjoint hd] at hi
    have hi' : (#(T ∩ zone U a):ℝ) + #(starSet (T \ A) x) ≤ #(T ∩ zone U b) := by
      exact_mod_cast hi
    push_cast
    linarith
