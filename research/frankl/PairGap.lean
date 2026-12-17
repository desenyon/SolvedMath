import Sevenths

/-! In the smaller x-free family take a test that charges the cheaper
copy of each pair. The saving in the final inequality is independent of y. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V}

def cheap (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) : ℝ :=
  min (lowerAt r w x i) (upperAt r w x i)

def pairedTest (r : X → Finset V) (w : X → ℝ) (x : V) (i : Lower r x) : ℝ :=
  lowerAt r w x i.val + upperAt r w x i.val + cheap r w x i.val

def pairGap (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) : ℝ :=
  if Original r x i then upperAt r w x i - cheap r w x i else 0

def variation (r : X → Finset V) (w : X → ℝ) (x : V) : ℝ :=
  ∑ i, pairGap r w x i

def pairedPrice (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) : ℝ :=
  if Original r x i then (if y ∈ i.val then 0 else cheap r w x i)
  else (if y ∈ i.val then upperAt r w x i else 0)

theorem pairGap_nonneg (w : X → ℝ) (i : Views r x) : 0 ≤ pairGap r w x i := by
  unfold pairGap cheap
  split
  · exact sub_nonneg.mpr (min_le_right _ _)
  exact le_rfl

theorem gap_bound (w : X → ℝ) (i : Views r x) : pairGap r w x i ≤ variation r w x :=
  single_le_sum (s := univ) (f := pairGap r w x)
    (fun j _ => pairGap_nonneg w j) (mem_univ i)

theorem Rows.paired_mass (b : Rows r w) (x) : Mass (lowerRow r x) (pairedTest r w x) := by
  refine ⟨fun i => ?_,?_⟩
  · have p : 0 ≤ lowerAt r w x i.val := atRow_nonneg b.mass _
    have q : 0 ≤ upperAt r w x i.val := atRow_nonneg b.mass _
    exact add_nonneg (add_nonneg p q) (le_min p q)
  intro i j s
  have a : lowerAt r w x i.val ≤ lowerAt r w x j.val := b.increasing s j.property
  have d := upper_mono b (i := i.val) (j := j.val) s
  exact add_le_add (add_le_add a d) (min_le_min a d)

theorem Rows.paired_pos (b : Rows r w) (y) (i : Views r x) :
    0 ≤ pairedPrice r w x y i := by
  have a : 0 ≤ lowerAt r w x i := atRow_nonneg b.mass _
  have d : 0 ≤ upperAt r w x i := atRow_nonneg b.mass _
  unfold pairedPrice cheap
  split <;> split <;> first | exact le_rfl | exact le_min a d | exact d

theorem Rows.paired_ok (b : Rows r w) (x y : V) :
    Allowance (traceRow r (kept r x)) (massAt r w x) (pairedPrice r w x y) := by
  refine b.budget _ (b.paired_pos y) ?_
  intro i j s d
  obtain ⟨_,g,h,n⟩ := b.charge i j s d
  have a : Original r x i := present (b.pair_of_drop i.property j.property s d).base
  have z : ¬Original r x j := n
  by_cases e : y ∈ i.val
  · have l : pairedPrice r w x y j = upperAt r w x j := by simp [pairedPrice,z,s e]
    linarith only [g,h,l,b.paired_pos y i]
  have l : pairedPrice r w x y i = atRow r w i.val := by
    simp only [pairedPrice,a,e,ite_true,ite_false,cheap,lowerAt,min_eq_left g]
  exact l.ge.trans (le_add_of_nonneg_right (b.paired_pos y j))

theorem paired_sum (h : Mass r w) (hy : y ∈ kept r x) :
    2 * (∑ i, pairedPrice r w x y i) + score (lowerRow r x) (pairedTest r w x) y +
    variation r w x = 2*freq r w y - size w + freq r w x := by
  let t (i : Views r x) := lowerAt r w x i + upperAt r w x i + cheap r w x i
  let g (i : Views r x) := t i * (sign y i.val:ℝ)
  have a : score (lowerRow r x) (pairedTest r w x) y =
      ∑ i : Views r x, if Original r x i then g i else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) g).symm
  rw [a,← price_sum h hy,test_score,score,variation,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : Original r x i <;> by_cases f : y ∈ i.val <;>
    simp [g,t,pairedPrice,price,pairGap,testRow,sign,e,f] <;> ring

theorem Least.pair_bound (b : Least r w) (hx : x ∈ ground r) :
    ∃ y ∈ kept r x, ∃ z ∈ kept r x,
      3 * size w + variation r w x ≤ freq r w x + 2*freq r w y + 4*freq r w z := by
  have t := b.lower_table hx
  have s := lower_ground r x
  obtain ⟨p,c⟩ := b.smaller t ((card_le_card s).trans_lt (card_lt_card (erase_ssubset hx)))
  obtain ⟨y,hy,e⟩ := c.toLaw.pick _ (c.safe _ (b.rows.paired_mass x)) t
  obtain ⟨z,hz,k⟩ := b.arbitrary hx (b.rows.paired_ok x y)
  exact ⟨y,s hy,z,hz,by linarith only [e,k,paired_sum b.mass (s hy)]⟩

end
end Frankl
