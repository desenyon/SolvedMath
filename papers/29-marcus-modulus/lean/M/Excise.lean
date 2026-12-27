module
public import M.Restrict

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset Sum Complex
variable {I : Type} [Fintype I] [LinearOrder I]

def point (i : I) := fun _ : Unit => i

omit [Fintype I] [LinearOrder I] in
theorem point_inj (i : I) : Function.Injective (point i) := fun _ _ _ => Subsingleton.elim _ _

theorem isolated {C : Matrix I I ℝ} (h : Cor C) (i : I) (hi : ∀ j, i ≠ j → C i j = 0) :
    (C.submatrix (fun k : Rest (point i) => k.val) Subtype.val).permanent = C.permanent := by
  let e := splitOff (point i) (point_inj i)
  have hh := mass_minor C e 1
  simp only [Perm.one_apply,h.diag,prod_const_one,one_mul] at hh
  rw [←Cor.total (C:=C)]
  apply Eq.trans hh.symm
  apply sum_congr rfl
  intro σ _
  split
  · rfl
  next hn =>
    have he : i ≠ σ i := fun hx => hn (fun _ => hx.symm)
    exact (prod_eq_zero (mem_univ i) (hi (σ i) he)).symm

variable {D : Type} [Fintype D] {V : I × Bool → D → ℂ}

def pairRest (V : I × Bool → D → ℂ) (i j : I) :=
  selectV V (fun z : Rest (pick i j) => z.val)

def singletonRest (V : I × Bool → D → ℂ) (i : I) :=
  selectV V (fun z : Rest (point i) => z.val)

omit [Fintype I] [LinearOrder I] in
theorem frame.pair_one (h : frame V) {i j : I}
    (he : (gram (selectV V (pick i j))).permanent.re ≤ 1) (a b : Bool) :
    gram V (i,a) (j,b) = 0 := by
  rw [←relabel _ enum4,h.table,four_re] at he
  have h1 := sq_nonneg ‖gram V (i,false) (j,false)‖
  have h2 := sq_nonneg ‖gram V (i,false) (j,true)‖
  have h3 := sq_nonneg ‖gram V (i,true) (j,false)‖
  have h4 := sq_nonneg ‖gram V (i,true) (j,true)‖
  have h5 := sq_nonneg ‖gram V (i,false) (j,false)*gram V (i,true) (j,true) +
    gram V (i,false) (j,true)*gram V (i,true) (j,false)‖
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  cases a <;> cases b <;> linarith

variable [Nonempty D]

theorem pair_split (V : I × Bool → D → ℂ) {i j : I} (e : i ≠ j) :
    (gram (selectV V (pick i j))).permanent.re * (gram (pairRest V i j)).permanent.re ≤
      (gram V).permanent.re :=
  lieb_blocks V (splitOff (pick i j) (pick_inj e))

theorem point_split (h : frame V) (i : I) :
    (gram (singletonRest V i)).permanent.re ≤ (gram V).permanent.re := by
  have he := lieb_blocks V (splitOff (point i) (point_inj i))
  change (gram (selectV V (fun _ : Unit => i))).permanent.re *
    (gram (singletonRest V i)).permanent.re ≤ _ at he
  rw [h.singleton,permanent_one,one_re,one_mul] at he
  exact he

def InductivePairs (V : I × Bool → D → ℂ) :=
  ∀ i j, i ≠ j → (modulusP (gram (pairRest V i j))).permanent ≤
    (gram (pairRest V i j)).permanent.re

theorem frame.minors (h : frame V) (ind : InductivePairs V)
    (bad : (gram V).permanent.re ≤ (modulusP (gram V)).permanent) :
    Minors (modulusP (gram V)) := by
  intro i j e
  let B := pairRest V i j
  have hb : frame B := h.select _
  exact (mul_le_mul (h.two i j) (ind i j e) hb.cor.pos.le (gram_real _).2).trans
    ((pair_split V e).trans bad)

theorem frame.identity (h : frame V) (ind : InductivePairs V)
    (he : (gram V).permanent.re ≤ 1) : gram V = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  by_cases e : i = j
  · subst j
    rw [h.entry,one_apply]
    simp
  rw [one_apply_ne (show (i,a) ≠ (j,b) from fun he => e (congrArg Prod.fst he))]
  apply h.pair_one
  have hb : frame (pairRest V i j) := h.select _
  have hk := hb.cor.one_le.trans (ind i j e)
  exact (le_mul_of_one_le_right (gram_real _).2 hk).trans ((pair_split V e).trans he)

end Modulus
