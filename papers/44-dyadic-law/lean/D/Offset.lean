module
public import D.Expand

@[expose] public section
noncomputable section
namespace Dyadic
open Finset
open scoped Classical
variable {n l : ℕ}

theorem total_omit (A : Rect n) (l : ℕ) :
    ∑ i, omitV A l i = ((n+1-l : ℕ) : F) * parity A univ univ l := by
  let U := pool A univ univ l
  have e (i : Rows n) : pool A (univ.erase i) univ l =
      U.filter (fun R => i ∉ R.image Prod.fst) := by
    ext R
    simp only [U,mem_filter,in_pool,mem_image,not_exists,not_and]
    constructor
    · rintro ⟨g,m⟩
      exact ⟨⟨g.restrict (erase_subset _ _) (Subset.refl _),m⟩,fun p hp =>
        (mem_erase.mp (g.allow _ hp).1).1⟩
    exact fun ⟨⟨g,m⟩,h⟩ => ⟨g.avoid.mpr h,m⟩
  simp only [omitV,parity,e,← sum_boole]
  rw [sum_comm]
  have g (R : Marks n) (m : R ∈ U) :
      (∑ i, if i ∉ R.image Prod.fst then (1:F) else 0) = ((n+1-l:ℕ):F) := by
    obtain ⟨p,r⟩ := in_pool.mp m
    rw [sum_boole,show univ.filter (fun i => i ∉ R.image Prod.fst) =
        univ \ R.image Prod.fst by ext; simp,
      card_sdiff_of_subset (subset_univ _),
      card_image_of_injOn (show Set.InjOn Prod.fst ↑R from fun _ a _ b => p.row _ a _ b),r]
    simp [Rows]
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,_root_.mul_comm]

theorem offset (A : Rect n) : ((∑ i, cofac A i : ℤ) : F) = (base n : F) := by
  simp only [Int.cast_sum,cofac_parity,blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  calc
    _ = ∑ l ∈ range (n+1), (if l=0 then (base n : F) else 0) * parity A univ univ l := by
      refine sum_congr rfl fun l hl => ?_
      rw [← Finset.mul_sum,total_omit,← _root_.mul_assoc,_root_.mul_comm (bit n l),
        base_bit (Nat.le_of_lt_succ (mem_range.mp hl))]
    _ = _ := by simp [ite_mul,parity_zero]

def intercept (A : Rect n) : ℤ := ((∑ i, cofac A i)-base n)/2

def digit (x : F) : ℤ := if x=1 then 1 else 0

def draw {I : Type} [Fintype I] (v : I → ℤ) (x : V I) : ℤ :=
  ∑ i, digit (x i) * v i

theorem affine (A : Rect n) (x : V (Rows n)) :
    (complete A x).permanent =
    2^h n * (base n + 2 * (intercept A + draw (fun i => -cofac A i) x)) := by
  have a : (2:ℤ) ∣ (∑ i, cofac A i)-base n := by
    have z : (((∑ i, cofac A i)-base n : ℤ) : F) = 0 := by rw [Int.cast_sub,offset,sub_self]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp z
  rw [expand,intercept,_root_.mul_add (2:ℤ),Int.mul_ediv_cancel' a,← _root_.add_assoc,add_sub_cancel,draw,
    Finset.mul_sum  _ _ (2:ℤ),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold sign digit
  split <;> ring
