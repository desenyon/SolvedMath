module
public import Spine.Matching

@[expose] public section
namespace Spine
open Finset
variable {C : Type} {k n : ℕ}

def Wins (C : Type) (k n : ℕ) : Prop :=
  ∃ (p : Fin n → (Fin k → C) → C)
    (g : Fin k → (Fin k → C) → (Fin n → C) → C),
    (∀ i x z y, (∀ j, j ≠ i → x j = z j) → g i x y = g i z y) ∧
    ∀ x y, Function.Injective x → (∀ i j, x i ≠ y j) →
      (∃ j, p j x = y j) ∨ ∃ i, g i x y = x i

variable [Fintype C] [DecidableEq C] [Inhabited C]

theorem page_covers (T : Family C k) (h : Fintype.card C ≤ expense T) :
    ∃ f : (Fin k → C) → C, ∀ a ∉ used T, ∃ x ∈ T, f x = a := by
  classical
  let U := (univ : Finset C) \ used T
  have hU : #U ≤ #T := by
    have he := card_sdiff_add_card_eq_card (subset_univ (used T))
    rw [card_univ] at he
    unfold U; unfold expense at h
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card T by simpa)
  let b := fun a : U => (e a).val
  have hb : Function.Injective b := fun x y he => e.injective (Subtype.ext he)
  refine ⟨Function.extend b Subtype.val (fun _ => default),?_⟩
  intro a ha
  let v : U := ⟨a,mem_sdiff.mpr ⟨mem_univ a,ha⟩⟩
  exact ⟨b v,(e v).property,hb.extend_apply _ _ v⟩

def remaining (p : Fin n → (Fin k → C) → C) (y : Fin n → C) : Family C k :=
  univ.filter fun x => Function.Injective x ∧ (∀ i j, x i ≠ y j) ∧ ∀ j, p j x ≠ y j

theorem solvable (hk : 0 < k) (hc : Fintype.card C ≤ price k)
    (hn : Fintype.card C ^ (Fintype.card C ^ k) ≤ n) : Wins C k n := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin k → C) → C) ≤ Fintype.card (Fin n) by
      simpa only [Fintype.card_fun,Fintype.card_fin])
  let p := Function.extend j id (fun _ _ => (default : C))
  have h : ∀ y, ∃ f : View C k → C, ∀ x ∈ remaining p y, ∃ i, f ⟨i,hide i x⟩ = x i := by
    intro y
    apply match_spine
    intro T ht hbad
    have hp : proper T := fun x hx => (mem_filter.mp (ht hx)).2.1
    have hl := lower_cost (by simpa using hk : 0 < Fintype.card (Fin k)) hbad hp
    rw [Fintype.card_fin] at hl
    obtain ⟨f,hf⟩ := page_covers T (hc.trans hl)
    have he : y (j f) ∉ used T := by
      intro hy
      obtain ⟨i,hi⟩ := used_mem.mp hy
      obtain ⟨x,hx,hxi⟩ := color_iff.mp hi
      exact (mem_filter.mp (ht hx)).2.2.1 i (j f) hxi
    obtain ⟨x,hx,hg⟩ := hf _ he
    apply (mem_filter.mp (ht hx)).2.2.2 (j f)
    unfold p
    rw [j.injective.extend_apply]
    exact hg
  choose f hf using h
  refine ⟨p,fun i x y => f y ⟨i,hide i x⟩,?_,?_⟩
  · intro i x z y he
    dsimp only
    rw [hide_iff.mpr he]
  · intro x y hx hxy
    by_cases g : ∃ l, p l x = y l
    · exact Or.inl g
    · exact Or.inr (hf y x (mem_filter.mpr ⟨mem_univ _,hx,hxy,not_exists.mp g⟩))

theorem necessary (hk : 0 < k) (h : Wins C k n) : Fintype.card C ≤ price k := by
  by_contra! he
  obtain ⟨S,hS,hp,hu⟩ := cost_attained hk he
  obtain ⟨p,g,hg,hw⟩ := h
  have hh : ∀ j, ∃ a, a ∉ used S ∧ a ∉ S.image (p j) := by
    intro j
    have ht := (card_union_le (used S) (S.image (p j))).trans
      (Nat.add_le_add_left card_image_le _)
    unfold expense at hu
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
      (show #(used S ∪ S.image (p j)) < #(univ : Finset C) by rw [card_univ]; omega)
    exact ⟨a,fun h => ha (mem_union_left _ h),fun h => ha (mem_union_right _ h)⟩
  choose y hy hy' using hh
  apply hS.not_ge
  apply covered_mass S (fun v => g v.1 v.2 y)
  intro x hx
  have hxy : ∀ i j, x i ≠ y j := by
    intro i j h
    exact hy j (used_mem.mpr ⟨i,color_iff.mpr ⟨x,hx,h⟩⟩)
  rcases hw x y (hp x hx) hxy with ⟨j,hj⟩|⟨i,hi⟩
  · exact False.elim (hy' j (mem_image.mpr ⟨x,hx,hj⟩))
  · exact ⟨i,(hg i _ x y (fun l hl => by simp [hide,hl])).trans hi⟩
