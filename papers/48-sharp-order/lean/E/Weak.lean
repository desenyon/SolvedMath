module
public import E.Deck

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n : ℕ}

def weight (a : V F n) := av (fun k => ind (a k ≠ 0))

def combination (a : V F n) (W : Arr F n m) : V F m :=
  fun k => ∑ r, a r * W k r

def Weak (W : Arr F n m) (δ : ℝ) :=
  ∃ a : V F n, a ≠ 0 ∧ weight a < δ ∧ weight (combination a W) < δ

theorem bil_coord {B : Form F n} (p : Polar B) (x y : V F n) :
    ∑ r, B x (unitV F r) * y r = B x y := by
  have e (S : Finset (Fin n)) :
      ∑ r ∈ S, B x (unitV F r) * y r = B x (∑ r ∈ S, y r • unitV F r) := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,p.zero]
    | @insert i S iS ih =>
      rw [sum_insert iS,sum_insert iS,p.plus,p.smul,ih,mul_comm]
  rw [e,show ∑ r, y r • unitV F r = y by ext i; simp [unitV,sum_apply,Pi.single_apply]]

theorem deck_null {W : Arr F (n+2) (n+1)} (b : Bad W) : NullAt (deck W 0) (W 0) := by
  apply (bil_ker _ _).mpr
  rw [head_cut]
  exact b.cols _

def gap (W : Arr F (n+3) (n+2)) (δ : ℝ) (j : Fin (n+2)) :=
  ind (Bad W ∧ ¬Detect (deck W 0) δ (W j))

theorem force_weak (odd : (2:F) ≠ 0) {W : Arr F (n+3) (n+2)} {δ : ℝ} (u : δ<1)
    (b : Bad W) (h : Heavy (deck W 0) δ) (k : av (gap W δ) < δ) : Weak W δ := by
  have e : ∃ j, Detect (deck W 0) δ (W j) := by
    by_contra! y
    have a : av (gap W δ) = 1 := by
      rw [← av_const (X:=Fin (n+2)) 1]
      exact av_eq fun i => yes ⟨b,y i⟩
    linarith
  obtain ⟨_,l,i,wi,_⟩ := e
  let B := deck W 0
  let a := fun r => B (unitV F i) (unitV F r)
  have p : Polar B := bilPolar _
  have d : Hollow B := bilHollow _
  refine ⟨a,?_,wi.1,lt_of_le_of_lt (av_le ?_) k⟩
  · obtain ⟨v,hv⟩ := wi.2
    exact fun g => hv (congrFun g v)
  intro j
  refine ind_mono fun v => ⟨b,?_⟩
  rintro ⟨_,r,wr,hr⟩
  exact v ((bil_coord p _ (W j)).trans (witness_forces odd p d l h wi wr hr))

variable [Fintype F]
theorem mean_gap (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :
    av (fun W : Arr F (n+3) (n+2) => av (gap W δ)) ≤ missRate F n δ := by
  rw [av_swap]
  apply av_bound
  intro j
  by_cases e : j=0
  · subst j
    unfold missRate
    apply av_le
    intro W
    apply ind_mono
    rintro ⟨b,g⟩
    refine ⟨b,?_⟩
    rintro ⟨l,i,w,_⟩
    exact g ⟨l,i,w,deck_null b _⟩
  exact (av_miss δ _ _ (Ne.symm e)).le

def weakRate (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  av (fun W : Arr F (n+2) (n+1) => ind (Bad W ∧ Weak W δ))

theorem heavy_le (odd : (2:F) ≠ 0) (n : ℕ) {δ : ℝ} (s : 0<δ) (u : δ<1) :
    heavyRate F (n+1) δ ≤ weakRate F (n+1) δ + (1/δ) * missRate F n δ := by
  apply le_trans _ (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (mean_gap F n δ) (by positivity)))
  rw [heavyRate,weakRate,← av_mul,← av_add]
  apply av_le
  intro W
  have r : 0 ≤ (1/δ)*av (gap W δ) :=
    mul_nonneg (by positivity) (av_nonneg fun _ => ind_nonneg _)
  by_cases b : Bad W ∧ Heavy (deck W 0) δ
  · rw [yes b]
    by_cases k : av (gap W δ)<δ
    · rw [yes (And.intro b.1 (force_weak odd u b.1 b.2 k))]
      exact le_add_of_nonneg_right r
    apply le_add_of_nonneg_of_le (ind_nonneg _)
    rw [div_mul_eq_mul_div,le_div_iff₀ s,one_mul,one_mul]
    exact le_of_not_gt k
  rw [no b]
  exact add_nonneg (ind_nonneg _) r
