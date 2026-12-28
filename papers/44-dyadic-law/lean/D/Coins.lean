module
public import D.Walk

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {k s : ℕ}

def count {X : Type} [Fintype X] (P : X → Prop) : ℕ :=
  #(univ.filter P)

theorem count_le {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ a, P a → Q a) :
    count P ≤ count Q := card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _,h a (mem_filter.mp ha).2⟩)

theorem count_inj {X Y : Type} [Fintype X] [Fintype Y] {P : X → Prop} {Q : Y → Prop}
    (f : X → Y) (h : ∀ a, P a → Q (f a))
    (g : ∀ a b, P a → P b → f a = f b → a=b) :
    count P ≤ count Q := by
  apply card_le_card_of_injOn f
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,h a (mem_filter.mp ha).2⟩
  · exact fun a ha b hb => g a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem count_all {X : Type} [Fintype X] (P : X → Prop) : count P ≤ Fintype.card X :=
  card_le_univ _

theorem count_prod {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) :
    count (fun u : X × Y => P u.1) = count P * Fintype.card Y := by
  unfold count
  rw [← card_univ (α:=Y),← card_product]
  congr 1
  ext
  simp

def target (c : V (Fin (k+1))) (w : V I) (A : M I J) : V I :=
  w + ∑ i, c i • walk A i

def Hit (c : V (Fin (k+1))) (w : V I) (A : M I J) : Prop :=
  Good A k ∧ walk A (k+1) = target c w A

def Ask (c : V (Fin (k+1))) (w : V I) (s : ℕ) (A : M I J) : Prop :=
  walk A (s+1) ⬝ᵥ walk A s = target c w A ⬝ᵥ walk A (2*s-k)

def Stage (c : V (Fin (k+1))) (w : V I) (s : ℕ) (A : M I J) : Prop :=
  ∀ i, k ≤ 2*i → i < s → Good A i ∧ Ask c w i A

variable {c : V (Fin (k+1))} {w : V I} {A B : M I J}

theorem Hit.stage (h : Hit c w A) : Stage c w k A := by
  intro i hi his
  refine ⟨h.1.mono his.le,?_⟩
  unfold Ask
  rw [← h.2,center A (i:=k+1) (j:=2*i-k) (s:=i) (by omega) (by omega)]

theorem Past.target_eq (h : Past A B k) : Dyadic.target c w A = Dyadic.target c w B := by
  unfold Dyadic.target
  exact congrArg (w + ·) (sum_congr rfl fun i _ => by rw [(h i (by omega)).1])

theorem Past.partial (h : Past A B s) (hs : s ≤ k) (hk : k ≤ 2*s) :
    target c w A ⬝ᵥ walk A (2*s-k) = target c w B ⬝ᵥ walk B (2*s-k) := by
  unfold target
  rw [add_dotProduct,add_dotProduct,show w ⬝ᵥ walk A (2*s-k) = w ⬝ᵥ walk B (2*s-k)
    by rw [(h _ (by omega : 2*s-k ≤ s)).1]]
  congr 1
  rw [sum_dotProduct,sum_dotProduct]
  apply sum_congr rfl
  intro i _
  rw [smul_dotProduct,smul_dotProduct,h.pair (by omega : i.val+(2*s-k) ≤ 2*s) (by omega)]

theorem Past.stage (h : Past A B s) (hs : s ≤ k) (g : Stage c w s A) :
    Stage c w s B := by
  intro i hi his
  have l := g i hi his
  refine ⟨(h.mono his.le).good l.1,?_⟩
  unfold Ask
  rw [← (h (i+1) his).1,← (h i his.le).1,← (h.mono his.le).partial (by omega) hi]
  exact l.2

def flip (s : ℕ) (A : M I J) := A + vecMulVec (probe A s) (probe Aᵀ s)

theorem Good.flipPast (g : Good A s) : Past A (flip s A) s :=
  alter g.probe.1 g.swap.probe.1

theorem Good.flipTwice (g : Good A s) : flip s (flip s A) = A := by
  rw [flip,← g.flipPast.probe,← g.flipPast.swap.probe]
  have aux (B : M I J) : B+B = 0 := by ext; exact twice _
  rw [flip,_root_.add_assoc,aux,_root_.add_zero]

theorem flip_fail (h : Good A s) (hs : s ≤ k) (hk : k ≤ 2*s) (ha : Ask c w s A) :
    ¬ Ask c w s (flip s A) := by
  unfold Ask at *
  rw [← h.flipPast.partial hs hk,← (h.flipPast s le_rfl).1,flip,
    advance h.probe.1 h.swap.probe,add_dotProduct,ha,h.probe.2]
  simp

variable [DecidableEq I] [DecidableEq J]

theorem stage_step (hs : s < k) (hk : k ≤ 2*s) :
    2 * count (X:=M I J) (Stage c w (s+1)) ≤ count (Stage c w s : M I J → Prop) := by
  let P : M I J → Prop := Stage c w (s+1)
  let Q : M I J → Prop := Stage c w s
  have sub (A : M I J) (ha : P A) : Q A := fun i a b => ha i a (by omega)
  have e : count P ≤ count (fun A => Q A ∧ ¬ P A) := by
    apply count_inj (flip s)
    · intro A h
      have a := h s hk (by omega)
      exact ⟨a.1.flipPast.stage hs.le (sub A h),fun hh =>
        flip_fail a.1 hs.le hk a.2 (hh s hk (by omega)).2⟩
    · intro A B h g eq
      exact (h s hk (by omega)).1.flipTwice.symm.trans
        ((congrArg (flip s) eq).trans (g s hk (by omega)).1.flipTwice)
  have he : count P + count (fun A => Q A ∧ ¬ P A) = count Q := by
    have a : univ.filter P = (univ.filter Q).filter P := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨sub x h,h⟩,And.right⟩
    unfold count
    rw [a]
    convert card_filter_add_card_filter_not (s:=univ.filter Q) P using 2
    congr 1
    ext
    simp
  change 2 * count P ≤ count Q
  omega

theorem stage_bound (c : V (Fin (k+1))) (w : V I) :
    2^(k/2) * count (Stage c w k : M I J → Prop) ≤ Fintype.card (M I J) := by
  suffices ∀ r ≤ k/2, 2^r * count (Stage c w (k-k/2+r) : M I J → Prop) ≤ Fintype.card (M I J) by
    simpa [Nat.sub_add_cancel (show k/2 ≤ k by omega)] using this (k/2) le_rfl
  intro r
  induction r with
  | zero => intro; simpa using count_all (Stage c w (k-k/2) : M I J → Prop)
  | succ r ih =>
    intro hr
    rw [pow_succ,Nat.mul_assoc,← Nat.add_assoc]
    exact (Nat.mul_le_mul_left _ (stage_step (by omega) (by omega))).trans (ih (by omega))
