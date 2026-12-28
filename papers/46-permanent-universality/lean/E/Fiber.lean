module
public import E.Mix

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {F : Type} [Field F] [Fintype F] (M : Mix F)
    {I : Type} [Fintype I] [DecidableEq I] (l : I → Dist F)

theorem atom_event {p : Dist F} (hp : Allowed M p) (P : F → Prop)
    (h : ∀ a b, P a → P b → a = b) : pr p P ≤ M.rho := by
  by_cases e : ∃ a, P a
  · obtain ⟨a,ha⟩ := e
    apply (pr_mono p (B:= fun b => b = a) (fun b hb => h b a hb ha)).trans
    simpa [pr,avg,ind] using atom_le M hp a
  push Not at e
  simpa [pr,ind,e] using M.rho_nn

theorem one_fiber (hl : ∀ i, Allowed M (l i)) (i : I) (P : (I → F) → Prop)
    (h : ∀ x a b, P (update x i a) → P (update x i b) → a = b) :
    pr (joint l) P ≤ M.rho := by
  rw [pr,resample_one l i]
  exact avg_bound _ (fun x => atom_event M (hl i) _ (h x))

theorem fibers (hl : ∀ i, Allowed M (l i)) (s : Finset I) (P : (I → F) → Prop)
    (h : ∀ x y, P x → P y → (∀ i ∉ s, x i = y i) → x = y) :
    pr (joint l) P ≤ M.rho ^ s.card := by
  induction s using Finset.induction_on generalizing P with
  | empty => simpa using pr_le (joint l) P
  | @insert i s hi ih =>
    let Q (x : I → F) := ∃ a, P (update x i a)
    have u : pr (joint l) Q ≤ M.rho ^ s.card := by
      apply ih
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩ e
      have d := h _ _ ha hb (by
        intro j hj
        simp only [mem_insert,not_or] at hj
        rw [update_of_ne hj.1,update_of_ne hj.1,e j hj.2])
      funext j
      by_cases w : j = i
      · exact w ▸ e i hi
      simpa [w] using congrFun d j
    rw [card_insert_of_notMem hi,pow_succ',pr,resample_one l i]
    apply le_trans _ (mul_le_mul_of_nonneg_left u M.rho_nn)
    rw [pr,← avg_mul]
    apply avg_le
    intro x
    by_cases g : Q x
    · rw [yes g,mul_one]
      apply atom_event M (hl i) (fun a => P (update x i a))
      intro a b ha hb
      have d := h _ _ ha hb (by
        intro j hj
        simp only [mem_insert,not_or] at hj
        rw [update_of_ne hj.1,update_of_ne hj.1])
      simpa using congrFun d i
    have w : ∀ a, ¬P (update x i a) := fun a ha => g ⟨a,ha⟩
    simp [g,w]

variable {n m d : ℕ}
omit [Fintype F] in
theorem add_inj {α : Type} {x : α} {u : Fin m → α} (h : Function.Injective u)
    (g : ∀ j, x ≠ u j) : Function.Injective (add x u) := by
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [add_zero,add_succ] at e
  · rfl
  · exact (g _ e).elim
  · exact (g _ e.symm).elim
  · rw [h e]

omit [Fintype F] in
theorem head_diff (A : Arr F n m) (r : Fin m → Fin n) (i : Fin n) {x y : V F n}
    (h : ∀ j, x (r j) = y (r j)) :
    minor (add x A) (add i r) - minor (add y A) (add i r) =
    (x i-y i) * minor A r := by
  rw [← minor_sub,expand,Fin.sum_univ_succ,cut_zero,add_zero,Pi.sub_apply]
  simp [h]

theorem tail_step {A : Arr F n m} (e : m+d=n) (h : ¬Bad A)
    (p : Fin n → Dist F) (hp : ∀ i, Allowed M (p i)) :
    pr (joint p) (fun x => Bad (add x A)) ≤ M.rho ^ d := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,g⟩ := h
  let s := univ \ univ.image r
  have a : s.card = d := by
    unfold s
    rw [card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hr,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  rw [← a]
  apply fibers M p hp
  intro x y hx hy u
  have same (j) : x (r j) = y (r j) :=
    u _ fun w => (mem_sdiff.mp w).2 (mem_image_of_mem r (mem_univ j))
  funext i
  by_cases w : i ∈ s
  · have hi : Injective (add i r) := add_inj hr fun j b =>
      (mem_sdiff.mp w).2 (mem_image.mpr ⟨j,mem_univ _,b.symm⟩)
    have t := head_diff A r i same
    rw [hx _ hi,hy _ hi,sub_zero] at t
    exact sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right g)
  exact u i w
