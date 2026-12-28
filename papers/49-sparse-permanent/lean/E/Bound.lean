module
public import E.Merge
public import E.Gain

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m k : ℕ} {M : Mix F}

def Bound (M : Mix F) (k m : ℕ) (a : ℝ) :=
  ∀ {n : ℕ}, m+k=n → ∀ L : Laws F n m, Valid M L → pr (entries L) Bad ≤ a

theorem Bound.mono {a b : ℝ} (h : Bound M k m a) (w : a ≤ b) : Bound M k m b :=
  fun e L hv => (h e L hv).trans w

theorem tail_bound (M : Mix F) (k m : ℕ) :
    Bound M k m (M.rho^(k+1) / (1-M.rho)) := by
  induction m generalizing k with
  | zero =>
    intro n _ L _
    have h : pr (entries L) Bad = 0 := by simp [pr,bad_empty]
    rw [h]
    exact div_nonneg (pow_nonneg M.rho_nn _) (sub_nonneg.mpr M.rho_lt.le)
  | succ m ih =>
    intro n d L hL
    rw [pr,split_entries]
    have u := ih (k+1) (by omega : m+(k+1)=n) (rest L) (rest_valid hL)
    calc
      _ ≤ avg (entries (rest L)) (fun A => ind (Bad A) + M.rho^(k+1)) := by
        apply avg_le
        intro A
        by_cases h : Bad A
        · rw [yes h]
          exact (pr_le _ _).trans (le_add_of_nonneg_right (pow_nonneg M.rho_nn _))
        rw [no h,zero_add]
        exact tail_step M (by omega : m+(k+1)=n) h _ (hL 0)
      _ ≤ _ := by
        rw [avg_add,avg_const]
        apply le_trans (add_le_add_left u _)
        have w := sub_pos.mpr M.rho_lt
        rw [pow_succ M.rho (k+1)]
        apply le_of_eq
        field_simp
        ring

theorem hits_bound {a : ℝ} (ha : 0 ≤ a) (d : m+k=n+1) (h : Bound M k m a)
    (L : Laws F (n+2) m) (hL : Valid M L) :
    avg (entries L) (fun A => hits (feat A)) ≤
      ((n+2:ℕ):ℝ) + ((n+2:ℕ):ℝ)^2 * a := by
  have u (i j : Fin (n+2)) :
      pr (entries L) (fun A => feat A i = feat A j) ≤ ind (i=j) + a := by
    by_cases t : i = j
    · rw [yes t]
      exact (pr_le _ _).trans (le_add_of_nonneg_right ha)
    rw [no t,zero_add]
    obtain ⟨e,he,he'⟩ := pair_perm t
    have g := h d (mergeL e L) (merge_valid e hL)
    rw [pr,← merge_avg] at g
    refine le_trans ?_ g
    apply pr_mono
    intro A w
    have p : Agree A ⊥ (e (Fin.succ 0)) (e 0) := by
      intro r
      rw [he,he',w,sub_self]
      exact zero_mem _
    exact fun r hr => merge_mem A e p r hr
  simp only [hits,avg_sum]
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => u i j)
  have w (i : Fin (n+2)) : ∑ j, ind (i=j) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ h => no (Ne.symm h)),yes rfl]
  simp only [sum_add_distrib,w,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)
