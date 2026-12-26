module
public import Spine.Onset
public import Spine.Result

@[expose] public section
namespace Spine
open Finset
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ}

def duo (a b : C) (i : Fin 2) : C := if i=0 then a else b

omit [Fintype C] [DecidableEq C] in
theorem duo_injective {a b : C} (h : a ≠ b) : Function.Injective (duo a b) := by
  intro i j he
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [duo,hi,hj,h,h.symm] at he <;> omega

def quiet (p : Fin n → (Fin 2 → C) → C) (s : Fin n → Fin 2)
    (x y : Fin 2 → C) : Prop :=
  (∀ i, y i ∈ pool true x) ∧ ∀ j, p j x ≠ y (s j)

theorem row_count (p : Fin n → (Fin 2 → C) → C) (s : Fin n → Fin 2)
    (hq : Fintype.card C = d+2) {x : Fin 2 → C} (hx : x ∈ states true C 2)
    [DecidablePred (quiet p s x)] :
    (d - #(univ.filter fun j => s j = 0)) * (d - #(univ.filter fun j => s j = 1) - 1) ≤
    #((states true C 2).filter (quiet p s x)) := by
  let W := fun i => univ.filter fun j => s j = i
  let A := fun i => pool true x \ (W i).image (fun j => p j x)
  have ha (i) : d - #(W i) ≤ #(A i) := by
    have ht := le_card_sdiff ((W i).image fun j => p j x) (pool true x)
    rw [pool_size (d:=d) hq hx] at ht
    exact (Nat.sub_le_sub_left card_image_le _).trans ht
  let S := (A 0).sigma fun a => (A 1).erase a
  have hc : (d-#(W 0))*(d-#(W 1)-1) ≤ #S := by
    unfold S
    rw [card_sigma]
    apply le_trans (Nat.mul_le_mul_right _ (ha 0))
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a _
    have he := ha 1
    by_cases h : a ∈ A 1
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  apply hc.trans
  apply card_le_card_of_injOn (fun z => duo z.1 z.2)
  · rintro ⟨a,b⟩ hh
    obtain ⟨ha,hb⟩ := mem_sigma.mp hh
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    have hm : ∀ i, duo a b i ∈ A i := by
      intro i
      by_cases hi : i=0
      · subst i; exact ha
      have hi' : i=1 := by omega
      subst i; exact hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun _ => duo_injective hne.symm⟩,?_⟩
    refine ⟨fun i => (mem_sdiff.mp (hm i)).1,?_⟩
    intro j he
    exact (mem_sdiff.mp (hm (s j))).2
      (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,he⟩)
  rintro ⟨a,b⟩ _ ⟨c,e⟩ _ h
  have h₁ : a=c := congrFun h 0
  have h₂ : b=e := congrFun h 1
  subst c e; rfl

theorem col_count (p : Fin n → (Fin 2 → C) → C) (s : Fin n → Fin 2)
    (hq : Fintype.card C = d+2) {y : Fin 2 → C} (hy : y ∈ states true C 2)
    [DecidablePred (fun x => quiet p s x y)]
    (g : Fin 2 → (Fin 2 → C) → C)
    (hg : ∀ i x z, (∀ j, j ≠ i → x j = z j) → g i x = g i z)
    (hw : ∀ x ∈ states true C 2, quiet p s x y → ∃ i, g i x = x i) :
    #((states true C 2).filter (fun x => quiet p s x y)) ≤ 2*d := by
  let S := (states true C 2).filter (fun x => quiet p s x y)
  let V := fun i => S.filter (fun x => g i x = x i)
  have hs : S ⊆ univ.biUnion V := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := hw x ha hb
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  apply (card_le_card hs).trans
  conv_rhs => lhs; rw [← Fintype.card_fin 2,← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  rw [← pool_size (d:=d) hq hy]
  let l : Fin 2 := if i=0 then 1 else 0
  apply card_le_card_of_injOn (fun x => x l)
  · intro x hx
    have hq' : quiet p s x y := (mem_filter.mp (mem_filter.mp hx).1).2
    exact pool_iff.mpr fun _ j => (pool_iff.mp (hq'.1 j) rfl l).symm
  intro x hx z hz he
  have h : ∀ j, j ≠ i → x j = z j := by
    intro j hj
    rw [show j=l by unfold l; split <;> omega]
    exact he
  funext j
  by_cases e : j=i
  · subst j
    exact (mem_filter.mp hx).2.symm.trans ((hg i x z h).trans (mem_filter.mp hz).2)
  exact h j e

theorem two_blocks (s : Fin n → Fin 2) (hq : Fintype.card C = d+2)
    (hw : Wins C 2 n) :
    (d - #(univ.filter fun j => s j = 0)) * (d - #(univ.filter fun j => s j = 1) - 1)
      ≤ 2*d := by
  classical
  obtain ⟨p,g,hg,hw⟩ := proper_game.mpr hw
  let S := states true C 2
  have hn : 0 < #S := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 2) ≤ Fintype.card C by rw [Fintype.card_fin,hq]; omega)
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,fun _ => e.injective⟩⟩
  have hr := sum_le_sum (s:=S) (fun x hx => row_count p s hq hx)
  have hc : ∀ y ∈ S, #(S.filter (fun x => quiet p s x y)) ≤ 2*d := by
    intro y hy
    apply col_count p s hq hy (fun i x => g i x (y ∘ s))
      (fun i x z => hg i x z _)
    intro x hx hh
    exact (hw x hx (y ∘ s) (fun j => hh.1 (s j))).resolve_left
      (fun ⟨j,hj⟩ => hh.2 j hj)
  have hl := sum_le_sum hc
  simp only [card_filter] at hr hl
  rw [sum_comm] at hr
  have hh := hr.trans hl
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  simpa only [card_filter] using Nat.le_of_mul_le_mul_left hh hn

def halves (j : Fin 8) : Fin 2 := if j.val < 4 then 0 else 1

theorem eight_pages {q : ℕ} (h : Wins (Fin q) 2 8) : q ≤ 10 := by
  by_contra! hq
  have he : q=11 := by
    have hh := upper (by omega) h
    rw [small.2.2.1] at hh
    omega
  subst q
  have hh := two_blocks (d:=9) halves (Fintype.card_fin _) h
  rw [show #(univ.filter fun j => halves j = 0) = 4 by decide,
      show #(univ.filter fun j => halves j = 1) = 4 by decide] at hh
  omega

theorem conjecture_nine_one :
    ¬ ∀ n : ℕ, 4 ≤ n →
      IsGreatest {q : ℕ | 0 < q ∧ Wins (Fin q) 2 n} (min (n+3) 11) := by
  intro h
  have hh : 11 ≤ 10 := eight_pages (h 8 (by decide)).1.2
  omega
