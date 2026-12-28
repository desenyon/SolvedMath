module
public import E.Volume

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n m d : ℕ} {A : Arr F n m} {r : Fin m → Fin n}

theorem add_inj {α : Type} {x : α} {u : Fin m → α} (h : Function.Injective u)
    (g : ∀ j, x ≠ u j) : Function.Injective (add x u) := by
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [add_zero,add_succ] at e
  · rfl
  · exact (g _ e).elim
  · exact (g _ e.symm).elim
  · rw [h e]

theorem head_diff (A : Arr F n m) (r : Fin m → Fin n) (i : Fin n) {x y : V F n}
    (h : ∀ j, x (r j) = y (r j)) :
    minor (add x A) (add i r) - minor (add y A) (add i r) =
    (x i-y i) * minor A r := by
  rw [← minor_sub,expand,Fin.sum_univ_succ,cut_zero,add_zero,Pi.sub_apply]
  simp [h]

theorem share {x y : V F n} (h : ∀ j, x (r j) = y (r j)) {i j : Fin n}
    (e : x i = y i) (u : minor (add x (add x A)) (add j (add i r)) = 0)
    (v : minor (add y (add y A)) (add j (add i r)) = 0)
    (odd : (2:F) ≠ 0) (g : minor (add x A) (add i r) ≠ 0) : x j = y j := by
  have ha : ∀ l, x (add i r l) = y (add i r l) := by
    intro l
    cases l using Fin.cases <;> simp [h,e]
  have a := head_diff (add x A) (add i r) j ha
  have b := head_diff (add y A) (add i r) j ha
  have c := head_diff A r i h
  rw [e,sub_self,zero_mul] at c
  rw [u,minor_flip A y x] at a
  rw [v,← sub_eq_zero.mp c] at b
  have d : (2:F) * ((x j-y j) * minor (add x A) (add i r)) = 0 := by
    rw [sub_zero] at b
    rw [two_mul]
    exact (congrArg₂ (·+·) a.symm b.symm).trans (by ring)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_left odd)).resolve_right g)

variable [Fintype F]

theorem fiber_bound (r : Fin m → Fin n) (e : m + d = n) (P : V F n → Prop)
    (L : ℕ) (h : ∀ s : Finset (V F n), (∀ x ∈ s, P x) →
      (∀ x ∈ s, ∀ y ∈ s, ∀ j, x (r j) = y (r j)) → #s ≤ L) :
    av (fun x => ind (P x)) ≤ (L : ℝ) / size F ^ d := by
  let s := univ.filter P
  let f (x : V F n) : V F m := fun j => x (r j)
  have a : #s ≤ Fintype.card (V F m) * L := by
    rw [card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=f) (fun _ _ => mem_univ _),
      ← card_univ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b _
    apply h
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
    intro x hx y hy j
    exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) j
  have b : (#s : ℝ) ≤ (Fintype.card (V F m):ℝ) * L := by exact_mod_cast a
  rw [av_count]
  apply (div_le_div_of_nonneg_right b (size_pos _).le).trans_eq
  have q := size_pos F
  change size (V F m) * L / size (V F n) = _
  unfold size V at *
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← e,pow_add]
  push_cast
  field_simp

theorem extend_bound (e : m+d=n) (h : ¬ Bad A) :
    av (fun x => ind (Bad (add x A))) ≤ 1 / size F ^ d := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,g⟩ := h
  apply le_trans (fiber_bound r e _ 1 _) (by simp)
  intro s u v
  apply card_le_one.mpr
  intro x hx y hy
  funext i
  by_cases w : ∃ j, r j = i
  · obtain ⟨j,rfl⟩ := w
    exact v x hx y hy j
  have hi : Function.Injective (add i r) := add_inj hr fun j b => w ⟨j,b.symm⟩
  have a := head_diff A r i (v x hx y hy)
  rw [u x hx _ hi,u y hy _ hi,sub_zero] at a
  exact sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right g)

theorem repeat_bound (odd : (2:F) ≠ 0) (e : m+d=n) (h : ¬ Bad A) :
    av (fun x => ind (Bad (add x (add x A)))) ≤ cap (size F) d := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,g⟩ := h
  apply le_trans (fiber_bound r e _ (1+d*(Fintype.card F-1)) _)
  · unfold cap size
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Fintype.card_pos (α:=F)),Nat.cast_one]
  intro s u v
  let I := univ \ univ.image r
  have gi (i) (hi : i ∈ I) (j) : i ≠ r j :=
    fun l => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨j,mem_univ _,l.symm⟩)
  have l : #I = d := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hr,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  rw [← l]
  apply volume
  · intro i hi j hj ij
    have a : Function.Injective (add j (add i r)) := by
      refine add_inj (add_inj hr (gi i hi)) ?_
      intro k
      cases k using Fin.cases with
      | zero => exact ij.symm
      | succ k => simpa using gi j hj k
    by_cases ex : ∃ z ∈ s, minor (add z A) (add i r) = 0
    · obtain ⟨z,hz,az⟩ := ex
      refine ⟨z i,fun x hx y hy b c => share (v x hx y hy) b (u x hx _ a) (u y hy _ a) odd ?_⟩
      intro k
      have t := head_diff A r i (v x hx z hz)
      rw [k,az,sub_zero] at t
      exact c (sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right g))
    exact ⟨0, fun x hx y hy b _ => share (v x hx y hy) b (u x hx _ a) (u y hy _ a) odd
      (fun k => ex ⟨x,hx,k⟩)⟩
  intro i hi x hx y hy
  have a : i ∈ univ.image r := by by_contra b; exact hi (mem_sdiff.mpr ⟨mem_univ _,b⟩)
  obtain ⟨j,_,rfl⟩ := mem_image.mp a
  exact v x hx y hy j
