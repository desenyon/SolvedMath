module
public import M.Loss
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace Spectral
open Finset
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I]
structure Simplex (a : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1

def t2 (a : I → ℝ) := ∑ i, a i^2
def t3 (a : I → ℝ) := ∑ i, a i^3

variable {a : I → ℝ}

omit [Fintype I] in
theorem atom {s : Finset I} (ha : ∀ i, 0 ≤ a i) {i : I} (hi : i ∈ s) :
    a i ≤ ∑ j ∈ s, a j := single_le_sum (f:=a) (fun j _ => ha j) hi

omit [Fintype I] in
theorem sq_cap {s : Finset I} {m : ℝ} (ha : ∀ i, 0 ≤ a i) (hm : ∀ i ∈ s, a i ≤ m) :
    ∑ j ∈ s, a j^2 ≤ m*(∑ j ∈ s, a j) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by rw [sq];exact mul_le_mul_of_nonneg_right (hm i hi) (ha i)

omit [Fintype I] in
theorem cu_cap {s : Finset I} {m : ℝ} (hm : ∀ i ∈ s, a i ≤ m) :
    ∑ j ∈ s, a j^3 ≤ m*(∑ j ∈ s, a j^2) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by rw [pow_succ'];exact mul_le_mul_of_nonneg_right (hm i hi) (sq_nonneg _)

omit [Fintype I] in
theorem sq_total {s : Finset I} (ha : ∀ i, 0 ≤ a i) :
    ∑ j ∈ s, a j^2 ≤ (∑ j ∈ s, a j)^2 := by
  rw [sq (∑ j ∈ s, a j)]
  exact sq_cap ha (fun _ hi => atom ha hi)

omit [Fintype I] in
theorem cu_total {s : Finset I} (ha : ∀ i, 0 ≤ a i) :
    ∑ j ∈ s, a j^3 ≤ (∑ j ∈ s, a j)^3 := by
  rw [pow_succ' (∑ j ∈ s, a j)]
  exact (cu_cap (fun _ hi => atom ha hi)).trans
    (mul_le_mul_of_nonneg_left (sq_total ha) (sum_nonneg fun i _ => ha i))

omit [Fintype I] in
theorem split_cap {s : Finset I} {m : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hm : ∀ i ∈ s, a i ≤ m) (hu : (∑ i ∈ s, a i) ≤ 2*m) :
    (∑ j ∈ s, a j^2) ≤ m^2+((∑ j ∈ s, a j)-m)^2 := by
  classical
  rcases s.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty];positivity
  obtain ⟨i,hi,hmax⟩ := exists_max_image s a e
  rcases le_total (a i) ((∑ i ∈ s, a i)-m) with h|h
  · have ht := sq_cap ha (s:=s) (m:=(∑ i ∈ s, a i)-m)
      (fun j hj => (hmax j hj).trans h)
    have pp : 0 ≤ m := (ha i).trans (hm i hi)
    linarith only [ht,mul_le_mul_of_nonneg_left hu pp]
  · have ht := sq_total (s:=s.erase i) ha
    rw [sum_erase_eq_sub hi,sum_erase_eq_sub hi] at ht
    linarith only [ht,mul_nonneg (sub_nonneg.mpr (hm i hi)) (sub_nonneg.mpr h)]

theorem Simplex.le (d : Simplex a) (i : I) : a i ≤ 1 :=
  (atom d.pos (mem_univ i)).trans_eq d.total

theorem Simplex.rem (d : Simplex a) (i : I) :
    0 ≤ b (t3 a)-a i+a i^2 := by
  classical
  have h := cu_total (s:=univ.erase i) d.pos
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),d.total] at h
  unfold b t3
  linarith

theorem Simplex.phi (d : Simplex a) (i : I) : 2*a i ≤ P (b (t3 a)) (a i) := by
  unfold P c
  linarith only [d.rem i]

theorem Simplex.sum_id (d : Simplex a) :
    ∑ i, a i*P (b (t3 a)) (a i) = 2*h (t2 a) (t3 a) := by
  calc
    _ = ∑ i, (c*b (t3 a)*a i+(2-c)*a i^2+c*a i^3) := by
      apply sum_congr rfl;intro i _;unfold P;ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,d.total]
      unfold h b t2 t3
      ring

theorem Simplex.weight (d : Simplex a) (i : I) :
    0 ≤ a i*P (b (t3 a)) (a i) :=
  mul_nonneg (d.pos i) (by linarith [d.phi i,d.pos i])

theorem Simplex.hpos (d : Simplex a) : 0 < h (t2 a) (t3 a) := by
  unfold h c
  have ht : 0 ≤ t2 a := sum_nonneg fun i _ => sq_nonneg _
  have hz : 0 ≤ t3 a := sum_nonneg fun i _ => pow_nonneg (d.pos i) _
  linarith

theorem Simplex.sum_tail (d : Simplex a) (i : I) :
    2*h (t2 a) (t3 a)-a i*P (b (t3 a)) (a i) ≤ (1-a i)*P (b (t3 a)) (1-a i) := by
  classical
  rw [← d.sum_id,← sum_erase_eq_sub (mem_univ i)]
  have et : ∑ j ∈ univ.erase i, a j = 1-a i := by rw [sum_erase_eq_sub (mem_univ i),d.total]
  conv_rhs => lhs; rw [← et]
  rw [sum_mul]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (d.pos j)
  have le := (atom d.pos hj).trans_eq et
  unfold P c
  linarith only [le,pow_le_pow_left₀ (d.pos j) le 2]

theorem Simplex.limits (d : Simplex a) (i : I) (hm : ∀ j, a j ≤ a i) :
    Limits (a i) (t2 a) (t3 a) := by
  classical
  have sqt := sq_total (s:=univ.erase i) d.pos
  have cut := cu_cap (s:=univ.erase i) (a:=a) (m:=∑ j ∈ univ.erase i, a j)
    (fun _ hj => atom d.pos hj)
  simp only [sum_erase_eq_sub (mem_univ i),d.total] at sqt cut
  refine ⟨d.pos i,d.le i,?_,cu_cap (fun j _ => hm j),?_,?_,?_⟩
  · simpa [d.total,t2] using sq_cap (s:=univ) d.pos (fun j _ => hm j)
  · unfold tail t2;linarith only [sqt]
  · unfold t3 t2;linarith only [cut]
  · intro hl
    have h := split_cap (s:=univ.erase i) d.pos (fun j _ => hm j)
      (by rw [sum_erase_eq_sub (mem_univ i),d.total];linarith)
    rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),d.total] at h
    unfold low tail t2
    linarith only [h]

theorem Simplex.row (d : Simplex a) (i : I) (hm : ∀ j, a j ≤ a i) :
    Row (a i) (t2 a) (t3 a) := by
  have mp : 0 < a i := by
    by_contra! hh
    linarith only [d.total,sum_nonpos (s:=univ) (fun j _ => (hm j).trans hh)]
  refine ⟨d.limits i hm,mp,sum_nonneg fun j _ => pow_nonneg (d.pos j) _,d.hpos,d.phi i,
    d.sum_tail i,?_⟩
  rw [← d.sum_id]
  exact single_le_sum (fun j _ => d.weight j) (mem_univ i)
end Spectral
