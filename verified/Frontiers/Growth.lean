import Frontiers.Extremum
/-! The order limit exists and is exactly the supremum over nonzero orders. -/
noncomputable section
namespace Palette
open Filter Topology Real Stars
variable (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] (k : ℕ)
def rate (n : ℕ) := (M C k n : ℝ) ^ (1/(n:ℝ))
def B := sSup (rate C k '' Set.Ici 1)

lemma mpos (n) : 0 < (M C k n : ℝ) := by
  exact_mod_cast (one_le C k n : 0 < M C k n)
lemma sc (m n : ℕ) : log (M C k m : ℝ) + log (M C k n : ℝ) ≤ log (M C k (m+n) : ℝ) := by
  rw [← log_mul (mpos C k m).ne' (mpos C k n).ne']
  exact log_le_log (mul_pos (mpos C k m) (mpos C k n)) (by exact_mod_cast combine C k m n)

lemma sub : Subadditive (fun n => -log (M C k n : ℝ)) := by
  intro m n
  simpa only [neg_add_rev,add_comm] using neg_le_neg (sc C k m n)

lemma log_bound (n : ℕ) : 2*log (M C k n : ℝ) ≤
    (n:ℝ) * ((k:ℝ)*Fintype.card C) * log (Fintype.card C : ℝ) := by
  have z := attain_bound C k (maximum C k n)
  have r := log_le_log (pow_pos (mpos C k n) 2)
    (show (M C k n : ℝ)^2 ≤ (Fintype.card C : ℝ)^(n*(k*Fintype.card C)) by exact_mod_cast z)
  rw [log_pow,log_pow] at r
  push_cast at r
  exact r

lemma lb : BddBelow (Set.range fun n : ℕ => -log (M C k n : ℝ) / (n:ℝ)) := by
  refine ⟨-(((k:ℝ)*Fintype.card C) * log (Fintype.card C : ℝ))/2,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n=0
  · simp only [hn,Nat.cast_zero,div_zero]
    have p := log_nonneg (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card C) :
      1 ≤ (Fintype.card C : ℝ))
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  rw [le_div_iff₀ (show 0 < (n:ℝ) by positivity)]
  linarith [log_bound C k n]

lemma formula (n : ℕ) : rate C k n = exp (-(-log (M C k n : ℝ) / (n:ℝ))) := by
  rw [rate,rpow_def_of_pos (mpos C k n),neg_div,neg_neg,mul_one_div]

lemma sup_eq : B C k = exp (-(sub C k).lim) := by
  have t := (sub C k).tendsto_lim (lb C k)
  have r : Tendsto (rate C k) atTop (𝓝 (exp (-(sub C k).lim))) := by
    simp_rw [show rate C k = fun n => exp (-(-log (M C k n : ℝ) / (n:ℝ))) from
      funext (formula C k)]
    exact t.neg.rexp
  have u : ∀ x ∈ rate C k '' Set.Ici 1, x ≤ exp (-(sub C k).lim) := by
    rintro _ ⟨n,hn,rfl⟩
    rw [formula,Real.exp_le_exp,neg_le_neg_iff]
    exact (sub C k).lim_le_div (lb C k) (Nat.ne_of_gt hn)
  exact le_antisymm (csSup_le (Set.nonempty_Ici.image (rate C k)) u)
    (le_of_tendsto r ((eventually_ge_atTop 1).mono
      (fun n h => le_csSup (s:=rate C k '' Set.Ici 1) ⟨_,u⟩ ⟨n,h,rfl⟩)))

theorem limit : Tendsto (rate C k) atTop (𝓝 (B C k)) := by
  rw [sup_eq, show rate C k = fun n => exp (-(-log (M C k n : ℝ) / (n:ℝ))) from
    funext (formula C k)]
  exact ((sub C k).tendsto_lim (lb C k)).neg.rexp

theorem graph_le {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty V] (G : Host V E) :
    (count C k G : ℝ) ^ (1/(Fintype.card V:ℝ)) ≤ B C k := by
  have b : count C k G ≤ M C k (Fintype.card V) :=
    le_csSup (bounded C k _) ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,G,rfl,rfl⟩
  refine le_trans (b:=rate C k (Fintype.card V)) (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast b) (by positivity)) ?_
  rw [formula,sup_eq,Real.exp_le_exp,neg_le_neg_iff]
  exact (sub C k).lim_le_div (lb C k) Fintype.card_ne_zero
end Palette
