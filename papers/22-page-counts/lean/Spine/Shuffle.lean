module
public import Spine.Average

@[expose] public section
namespace Spine
open Finset Equiv

abbrev Draw (k q : ℕ) := Option (Fin k) → Equiv.Perm (Fin q)
variable {k q d r n : ℕ} {b : Bool}

def flip (u : Option (Fin k)) (s z : Fin q) : Equiv.Perm (Draw k q) where
  toFun a i := if i = u then (swap s z).trans (a i) else a i
  invFun a i := if i = u then (swap s z).trans (a i) else a i
  left_inv a := by funext i; ext l; by_cases e : i = u <;> simp [e]
  right_inv a := by funext i; ext l; by_cases e : i = u <;> simp [e]

theorem flip_same (a : Draw k q) (u : Option (Fin k)) (s z : Fin q) :
    flip u s z a u s = a u z := by simp [flip]

theorem flip_other (a : Draw k q) {u v : Option (Fin k)} {s z l : Fin q}
    (h : v = u → l ≠ s ∧ l ≠ z) :
    flip u s z a v l = a v l := by
  by_cases e : v=u
  · obtain ⟨h₁,h₂⟩ := h e
    simp [flip,e,swap_apply_of_ne_of_ne h₁ h₂]
  simp [flip,e]

def row (b : Bool) (i : Fin k) : Option (Fin k) := if b then none else some i

def site (hq : q = palette b k d) (hd : 0 < d) (i : Fin k) : Fin q :=
  ⟨if b then d+i.val else 0,by cases b <;> simp [palette] at * <;> omega⟩

def base (hq : q = palette b k d) (i : Fin d) : Fin q :=
  ⟨i.val,by unfold palette at hq; omega⟩

theorem base_inj (hq : q = palette b k d) : Function.Injective (base hq) := by
  intro i j he; exact Fin.ext (congrArg (@Fin.val q) he)

theorem apart (hq : q = palette b k d) (hd : 0 < d) (i : Fin k)
    (h : row b i = none) (j : Fin d) : site hq hd i ≠ base hq j := by
  cases b
  · simp [row] at h
  intro he
  have := congrArg Fin.val he
  simp [site,base] at this
  omega

def spineAt (hq : q = palette b k d) (hd : 0 < d) (a : Draw k q) (i : Fin k) :=
  a (row b i) (site hq hd i)

def sampleAt (hq : q = palette b k d) (hr : r ≤ d) (a : Draw k q) (j : Fin r) :=
  a none (base hq (Fin.castLE hr j))

theorem spine_legal (hq : q = palette b k d) (hd : 0 < d) (a : Draw k q) :
    spineAt hq hd a ∈ states b (Fin q) k := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro he i j hij
  subst b
  have h := congrArg Fin.val ((a none).injective hij)
  simp [site] at h
  exact Fin.ext h

theorem sample_legal (hq : q = palette b k d) (hd : 0 < d) (hr : r ≤ d)
    (a : Draw k q) (j : Fin r) :
    sampleAt hq hr a j ∈ pool b (spineAt hq hd a) := by
  apply pool_iff.mpr
  intro he i hi; subst b
  exact apart hq hd i rfl _ ((a none).injective hi)

theorem sample_inj (hq : q = palette b k d) (hr : r ≤ d) (a : Draw k q) :
    Function.Injective (sampleAt hq hr a) := by
  intro i j he
  exact Fin.ext (congrArg (@Fin.val d) (base_inj hq ((a none).injective he)))

theorem page_bound (hq : q = palette b k d) (hd : 0 < d) (hr : r ≤ d)
    (p : (Fin k → Fin q) → Fin q) (j : Fin r) :
    avg (fun a => if p (spineAt hq hd a) = sampleAt hq hr a j then 1 else 0) ≤
      1/(d:ℝ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let s := base hq (Fin.castLE hr j)
  let E := fun l => flip (k:=k) none s (base hq l)
  have he (a : Draw k q) (l) : spineAt hq hd (E l a) = spineAt hq hd a := by
    funext i
    exact flip_other a fun h => ⟨apart hq hd i h _,apart hq hd i h _⟩
  conv_rhs => rw [← Fintype.card_fin d]
  apply avg_swap E (fun a => p (spineAt hq hd a) = sampleAt hq hr a j)
  intro a i l hi hl
  rw [he] at hi hl
  apply base_inj hq
  apply (a none).injective
  exact (flip_same a none s (base hq i)).symm.trans
    ((hi.symm.trans hl).trans (flip_same a none s (base hq l)))

def tailPos (hr : r < d) (l : Fin (d-r)) : Fin d := ⟨r+l.val,by omega⟩

theorem tail_inj (hr : r < d) : Function.Injective (tailPos hr) := by
  intro i j he
  have hh := congrArg Fin.val he
  simp [tailPos] at hh
  exact Fin.ext hh

theorem spine_bound (hq : q = palette b k d) (hd : 0 < d) (hr : r < d)
    (g : (Fin k → Fin q) → (Fin n → Fin q) → Fin q) (i : Fin k)
    (hg : ∀ x z y, (∀ j, j ≠ i → x j = z j) → g x y = g z y)
    (v : Fin n → Fin r) :
    avg (fun a => if g (spineAt hq hd a) (sampleAt hq hr.le a ∘ v) =
        spineAt hq hd a i then 1 else 0) ≤ 1/((d-r:ℕ):ℝ) := by
  let _ : NeZero (d-r) := ⟨by omega⟩
  let s := site hq hd i
  let z := fun l => base hq (tailPos hr l)
  let E := fun l => flip (row b i) s (z l)
  let G := fun a => g (spineAt hq hd a) (sampleAt hq hr.le a ∘ v)
  have he (a : Draw k q) (l) : G (E l a) = G a := by
    have hy : sampleAt hq hr.le (E l a) = sampleAt hq hr.le a := by
      funext j
      apply flip_other
      intro h
      refine ⟨(apart hq hd i h.symm _).symm,?_⟩
      intro heq
      have hh := congrArg Fin.val (base_inj hq heq)
      simp [tailPos] at hh
      omega
    unfold G
    rw [hy]
    apply hg
    intro j hj
    apply flip_other
    intro h
    have hb : b = true := by
      cases b
      · simp [row,hj] at h
      rfl
    refine ⟨?_,apart hq hd j (by simp [row,hb]) _⟩
    intro heq
    have hh := congrArg Fin.val heq
    simp [s,site,hb] at hh
    exact hj (Fin.ext hh)
  conv_rhs => rw [← Fintype.card_fin (d-r)]
  apply avg_swap E (fun a => G a = spineAt hq hd a i)
  intro a j l h₁ h₂
  rw [he] at h₁ h₂
  apply tail_inj hr
  apply base_inj hq
  apply (a (row b i)).injective
  exact (flip_same a (row b i) s (z j)).symm.trans
    ((h₁.symm.trans h₂).trans (flip_same a (row b i) s (z l)))
