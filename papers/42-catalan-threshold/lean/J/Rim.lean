module
public import J.Octagon
public import J.Polygon

@[expose] public section
noncomputable section
namespace Web
open Finset Real

variable {p q r : ℕ}

def offset (i j : Fin p) : ℕ := if i.val ≤ j.val then j.val-i.val else p+j.val-i.val

theorem offset_swap (i j : Fin p) (h : i ≠ j) : offset i j + offset j i = p := by
  unfold offset
  rw [Ne,Fin.ext_iff] at h
  split <;> split <;> omega

def row (r : ℕ) (i : Fin p) := univ.filter fun j =>
  r+1 ≤ min (offset i j) (offset j i)

theorem row_formula (hp : p = q+2*r+1) (i : Fin p) (g : ℕ → ℝ) :
    (∑ j ∈ row r i, g (offset i j)) = ∑ k ∈ range q, g (r+1+k) := by
  have hk (j : Fin p) (hj : j ∈ row r i) : r+1 ≤ offset i j ∧ offset i j < r+1+q := by
    simp only [row,mem_filter,mem_univ,true_and,le_min_iff] at hj
    have hh : i ≠ j := by
      rintro rfl
      simp [offset] at hj
    have he := offset_swap i j hh
    omega
  apply sum_bij (fun j _ => offset i j - (r+1))
  · intro j hj
    have hh := hk j hj
    rw [mem_range]
    omega
  · intro j hj l hl he
    have h := hk j hj
    have h' := hk l hl
    have he' : offset i j = offset i l := by omega
    unfold offset at he'
    apply Fin.ext
    split at he' <;> split at he' <;> omega
  · intro k h
    rw [mem_range] at h
    let j : Fin p := ⟨if i.val+r+1+k < p then i.val+r+1+k else i.val+r+1+k-p,
      by split <;> omega⟩
    have he : offset i j = r+1+k := by unfold offset; dsimp [j]; split_ifs <;> omega
    have hn : i ≠ j := by
      intro hij
      rw [← hij] at he
      simp [offset] at he
      omega
    have ht := offset_swap i j hn
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,le_min (by omega) (by omega)⟩,by omega⟩
  · intro j hj
    rw [Nat.add_sub_of_le (hk j hj).1]

def angle (i : Fin p) := 2*π*i.val / p
def rim (i : Fin p) : V := scale (√a) (cos (angle i),sin (angle i))

theorem rim_norm (i : Fin p) : dot (rim i) (rim i) = a := by
  apply ds_self _ (by norm_num [a])
  simp [dot,←sq,cos_sq_add_sin_sq]

theorem rim_dot (i j : Fin p) : dot (rim i) (rim j) = a*cos (2*π*offset i j/p) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (by have := i.isLt; omega : p ≠ 0)
  have he : cos (2*π*offset i j/p) = cos (angle j - angle i) := by
    unfold offset angle
    split
    next h =>
      rw [Nat.cast_sub h]
      congr 1; ring
    next h =>
      rw [Nat.cast_sub (by omega),Nat.cast_add]
      rw [show 2*π*(p+(j.val:ℝ)-i.val)/p = 2*π*j.val/p-2*π*i.val/p+2*π by field_simp;ring,
        cos_add_two_pi]
  rw [rim,rim,ds,mul_self_sqrt (by norm_num [a]),he,cos_sub]
  unfold dot; dsimp; ring

theorem rim_row {n : ℕ} (hp : p = n+1+2*r+1) (he : 2*(p:ℝ)*edge = n) (i : Fin p) :
    samples p edge n - (n+1:ℝ)/10^12 ≤
    ∑ j ∈ row r i, log (1-dot (rim i) (rim j)) := by
  simp_rw [rim_dot]
  rw [row_formula hp i (fun d => log (1-a*cos (2*π*d/p)))]
  have hh : samples p edge n - (n+1:ℝ)/10^12 =
      ∑ k ∈ range (n+1), (f (grid p edge k)-1/10^12) := by
    rw [sum_sub_distrib,samples,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [hh]
  apply sum_le_sum
  intro k hk
  obtain ⟨hc,hv⟩ := arc hp he (by norm_num [edge]) hk
  have ha : 0 < a := by norm_num [a]
  have hl : -1/10^12 ≤ log a := by
    apply le_trans _ (log_rate (by norm_num : (0:ℝ) ≤ 1/10^13) le_rfl (by norm_num))
    norm_num
  rw [← hv,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have hb : a*chord p r k ≤ 1-a*cos (2*π*((r:ℝ)+1+k)/p) := by
    unfold chord
    linarith [show a ≤ 1 by norm_num [a]]
  apply le_trans _ (log_le_log (mul_pos ha hc) hb)
  rw [log_mul ha.ne' hc.ne']
  linarith
