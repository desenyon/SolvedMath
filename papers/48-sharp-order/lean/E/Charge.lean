module
public import E.Small

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

def charge (F : Type) [Field F] [Fintype F] (n : ℕ) (u : V F n) (δ : ℝ) :=
  ind (u=0) + ind (few u δ)*beta F (n-1) (n-2)

theorem charge_nonneg (u : V F n) (δ : ℝ) : 0 ≤ charge F n u δ :=
  add_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (beta_nonneg _ _ _))

theorem charge_le (odd : (2:F) ≠ 0) {δ : ℝ} (s : SmallWeight F δ) :
    ∀ᶠ n : ℕ in atTop, av (fun u => charge F n u δ) ≤ 2 / size F ^ n := by
  have b := light_decay odd
  have h : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (baseS^2)^n * beta F (n-1) (n-2) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2,(tendsto_sub_atTop_nat 2).eventually b] with n hn g
    have t : 1 ≤ (baseS^2)^(n-2+1) := one_le_pow₀ (by unfold baseS; norm_num)
    have a : n-2+1=n-1 := by omega
    rw [Nat.sub_add_cancel hn] at g
    refine ⟨hn,le_trans ?_ g⟩
    apply mul_le_mul (le_mul_of_one_le_right (by positivity) t) _ (beta_nonneg _ _ _) (by
      unfold baseS; positivity)
    rw [a]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  filter_upwards [h] with n g
  rw [show (fun u => charge F n u δ) = (fun u => ind (u=0) + ind (few u δ)*beta F (n-1) (n-2))
    from rfl,av_add,av_one,av_rmul,av_count,vec_size]
  rw [div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (size_pos F).le _)
  have l := (mul_le_mul_of_nonneg_right (s.2.2 n (by omega)) (beta_nonneg F (n-1) (n-2))).trans g.2
  exact le_trans (add_le_add (le_refl _) l) (by norm_num)

def column_sparse (A : Arr F n m) (δ : ℝ) :=
  ∃ j, few (A j) δ

theorem charge_col (δ : ℝ) (x : V F (n+2)) (k : m ≤ n) :
    av (fun A : Arr F (n+2) m => ind (Bad (add x A) ∧ few x δ)) ≤
      charge F (n+2) x δ := by
  by_cases h : x=0
  · unfold charge
    rw [yes h]
    apply (av_bound fun _ => ind_le_one _).trans
    exact le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (beta_nonneg _ _ _))
  simp only [ind_and,av_rmul,charge,no h,zero_add,add_tsub_cancel_right]
  rw [mul_comm _ (ind _)]
  exact mul_le_mul_of_nonneg_left (fixed_short x h k) (ind_nonneg _)

theorem charge_sparse (δ : ℝ) (k : m ≤ n) :
    av (fun A : Arr F (n+2) (m+1) => ind (Bad A ∧ column_sparse A δ)) ≤
      ((m:ℝ)+1) * av (fun u => charge F (n+2) u δ) := by
  rw [← show (#(univ : Finset (Fin (m+1))) : ℝ) = (m:ℝ)+1 by simp]
  apply sum_charge _ _ (fun j A => Bad A ∧ few (A j) δ)
  · rintro W ⟨b,j,g⟩
    exact ⟨j,mem_univ _,b,g⟩
  intro j _
  rw [av_perm (swap 0 j),av_cons]
  apply av_le
  intro x
  apply le_trans _ (charge_col δ x k)
  apply av_le
  intro A
  apply ind_mono
  rintro ⟨h,g⟩
  exact ⟨by simpa using h.cols (swap 0 j),by simpa only [swap_apply_right,add_zero] using g⟩
