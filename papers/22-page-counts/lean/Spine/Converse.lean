module
public import Spine.Palette

@[expose] public section
namespace Spine
open Finset Real
variable {k q d r n : ℕ} {b : Bool}

theorem rescued (P : Fin r → Fin q) (v : Fin n → Fin r) (f : Fin n → Fin q)
    (g x : Fin k → Fin q)
    (h : (∃ j, f j = P (v j)) ∨ ∃ i, g i = x i) :
    noneRight P f v ≤ ∑ i, pulse (g i) (x i) := by
  have h0 : ∀ i ∈ univ, 0 ≤ pulse (g i) (x i) := by
    intro i _; unfold pulse; split <;> norm_num
  by_cases he : ∃ j, f j = P (v j)
  · obtain ⟨j,hj⟩ := he
    unfold noneRight
    rw [prod_eq_zero (mem_univ j) (by simp [pulse,hj])]
    exact sum_nonneg h0
  obtain ⟨i,hi⟩ := h.resolve_left he
  apply le_trans _ (single_le_sum h0 (mem_univ i))
  simp [noneRight,pulse,hi,not_exists.mp he]

theorem finite_necessary (hq : q = palette b k d) (hr : r < d) (hr' : 1 < r)
    (hw : Can b (Fin q) k n) :
    exp (-((n:ℝ)*r/d)/((r:ℝ)-1)) ≤ k/((d:ℝ)-r) := by
  obtain ⟨p,g,hg,hw⟩ := hw
  have hd : 0 < d := by omega
  let X := spineAt hq hd
  let P := sampleAt hq hr.le
  let F := fun a v i => pulse (g i (X a) (P a ∘ v)) (X a i)
  have hn : ∀ a (v : Fin n → Fin r), noneRight (P a) (fun j => p j (X a)) v ≤
      ∑ i, F a v i := by
    intro a v
    exact rescued (P a) v _ _ _ (hw _ (spine_legal hq hd a) (P a ∘ v)
      (fun j => sample_legal hq hd hr.le a (v j)))
  apply (lower_avg hq hd hr.le hr' p).trans
  apply (avg_le (fun a => avg_le (hn a))).trans
  rw [avg_comm]
  let _ : NeZero r := ⟨by omega⟩
  have he : ∀ v, avg (fun a => ∑ i, F a v i) ≤ k/((d:ℝ)-r) := by
    intro v
    rw [avg_sum]
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => spine_bound hq hd hr (g i) i (hg i) v))
    simp [Nat.cast_sub hr.le]
    exact le_of_eq (by ring)
  exact (avg_le he).trans (avg_const _).le

theorem necessary_log (hq : q = palette b k d) (hr : r < d) (hr' : 1 < r)
    (hk : 0 < k) (hw : Can b (Fin q) k n) :
    (1-1/(r:ℝ))*log (((d:ℝ)-r)/k) ≤ (n:ℝ)/d := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hr₁ : (1:ℝ)<r := by exact_mod_cast hr'
  have hr₂ : (r:ℝ)<d := by exact_mod_cast hr
  have hh := log_le_log (exp_pos _) (finite_necessary hq hr hr' hw)
  rw [log_exp,← inv_div ((d:ℝ)-r) (k:ℝ),log_inv] at hh
  have hr₃ : (0:ℝ)<r := by linarith
  rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by linarith : (0:ℝ)<r-1)] at hh
  apply le_of_mul_le_mul_right _ hr₃
  calc
    _ = log (((d:ℝ)-r)/k)*(r-1) := by field_simp
    _ ≤ _ := hh.trans (by exact le_of_eq (by ring))
