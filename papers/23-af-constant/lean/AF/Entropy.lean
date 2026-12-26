module
public import AF.Pencil

@[expose] public section
noncomputable section
namespace AF
open Finset Real Sum
variable {I : Type} [Fintype I]

theorem log_average {w x : I → ℝ} {s : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) (hs : 0 < s)
    (he : ∑ i, w i * x i = s) :
    ∑ i, w i * log (x i) ≤ log s := by
  have h (i) : w i * log (x i) ≤ w i * log s + w i * x i / s - w i := by
    have hg := log_le_sub_one_of_pos (div_pos (hx i) hs)
    rw [log_div (hx i).ne' hs.ne'] at hg
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hg (hw i)]
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans
  rw [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,
    hw',he,div_self hs.ne',one_mul,add_sub_cancel_right]

theorem mate_log [Nonempty I] {a y : I → ℝ} (ha : ∀ j, 0 < a j)
    (ht : ∑ j, a j = 1) (hy : ∀ j, 0 < y j) :
    ∑ j, ((1-a j)*log (y j)-a j*log (a j)) ≤
      log ((∏ j, y j)*∑ j, (y j)⁻¹) := by
  have hs : 0 < ∑ j, (y j)⁻¹ := sum_pos (fun j _ => inv_pos.mpr (hy j)) univ_nonempty
  have he : ∑ j, a j * (y j * a j)⁻¹ = ∑ j, (y j)⁻¹ := by
    apply sum_congr rfl
    intro j _
    have h := ha j
    field_simp
  have h := log_average (fun j => (ha j).le) ht (fun j => inv_pos.mpr
    (mul_pos (hy j) (ha j))) hs he
  rw [log_mul (prod_pos (fun j _ => hy j)).ne' hs.ne',log_prod (fun j _ => (hy j).ne')]
  apply le_trans _ (add_le_add_right h _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by
    rw [log_inv,log_mul (hy j).ne' (ha j).ne']; exact le_of_eq (by ring)

theorem entropy_credit {a : ℝ} (h : 0 ≤ a) (ha : a < 1) :
    -a + a^2/4 ≤ (1-a)*log (1-a) := by
  let s := √(1-a)
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have he : s^2 = 1-a := sq_sqrt (by linarith)
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,show log s = log (1-a)/2 from log_sqrt (by linarith)] at ht
  have hk := mul_le_mul_of_nonneg_left ht (sq_nonneg s)
  rw [mul_sub,show s^2*s⁻¹ = s by field_simp,he] at hk
  have hn : a ≤ 2*(1-s) := by nlinarith [sq_nonneg (1-s)]
  have hh := pow_le_pow_left₀ h hn 2
  nlinarith

variable [DecidableEq I]
def mateVal (x : Key I → ℝ) := ∏ i : I,
  (∏ j, x (inr (i,j)))*∑ j, (x (inr (i,j)))⁻¹

theorem mate_value {x : Key I → ℝ} (hx : ∀ p, 0 < x p) :
    partner (fun p => x p) = (mateVal x:ℂ) := by
  unfold partner mateVal
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [omit_prod (z:=fun j => (x (inr (i,j)):ℂ)) (fun j => Complex.ofReal_ne_zero.mpr
    (hx _).ne')]
  simp

omit [DecidableEq I] in
theorem mate_bound [Nonempty I] {x : Key I → ℝ} {a : I → I → ℝ}
    (ha : ∀ i j, 0 < a i j) (ht : ∀ i, ∑ j, a i j = 1) (hx : ∀ p, 0 < x p) :
    exp (∑ i, ∑ j, ((1-a i j)*log (x (inr (i,j)))-a i j*log (a i j))) ≤ mateVal x := by
  rw [exp_sum]
  apply prod_le_prod₀ (fun i _ => (exp_pos _).le)
  intro i _
  have h := mate_log (ha i) (ht i) (fun j => hx (inr (i,j)))
  exact (le_log_iff_exp_le (mul_pos (prod_pos fun j _ => hx _)
    (sum_pos (fun j _ => inv_pos.mpr (hx _)) univ_nonempty))).mp h
