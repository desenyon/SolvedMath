module
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
namespace Bases
open Real Finset
variable {I H T : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype T]

def Determines (c : H → I → I) (s : Finset I) :=
  ∀ g h, (∀ i ∈ s, c g i = c h i) → g = h

def frequency (w : T → ℝ) (B : T → Finset I) (i : I) :=
  ∑ t, if i ∈ B t then w t else 0

structure Packing (c : H → I → I) (B : T → Finset I) (w : T → ℝ) (α : ℝ) : Prop where
  det : ∀ t, Determines c (B t)
  nonneg : ∀ t, 0 ≤ w t
  total : ∑ t, w t = 1
  bound : ∀ i, frequency w B i ≤ α

variable {c : H → I → I} {B : T → Finset I} {w : T → ℝ} {α : ℝ} {p : ℕ}
  {f : I → I → ℝ}

theorem restricted_sum (s : Finset I) (hd : Determines c s)
    (hf : ∀ i j, 0 ≤ f i j) (hr : ∀ i, ∑ j, f i j = 1) :
    (∑ g, ∏ i ∈ s, f i (c g i)) ≤ 1 := by
  classical
  let q : H → (↥s → I) := fun g i => c g i
  have hq : Function.Injective q := by
    intro g h e
    exact hd g h fun i hi => congrFun e (⟨i,hi⟩ : ↥s)
  let F := fun x : ↥s → I => ∏ i : ↥s, f i (x i)
  have h := sum_le_univ_sum_of_nonneg (s:=univ.image q)
    (f:=F) (fun _ => prod_nonneg fun _ _ => hf _ _)
  rw [sum_image hq.injOn] at h
  have he : ∑ x, F x = 1 := by
    unfold F
    rw [←Fintype.prod_sum (κ:=fun _ : ↥s => I) (fun (i : ↥s) j => f i j)]
    exact prod_eq_one fun i _ => hr _
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro g _
  exact prod_subtype s (fun _ => Iff.rfl) (fun i => f i (c g i))

omit [Fintype H] in
theorem inclusion (h : Packing c B w α) (hf : ∀ i j, 0 ≤ f i j) (g : H) :
    (∏ i, f i (c g i) ^ frequency w B i) =
      ∏ t, (∏ i ∈ B t, f i (c g i)) ^ w t := by
  have eq (i : I) : f i (c g i) ^ frequency w B i =
      ∏ t, if i ∈ B t then f i (c g i) ^ w t else 1 := by
    unfold frequency
    rw [rpow_sum_of_nonneg (hf _ _) (by
      intro t _; split; exact h.nonneg t; exact le_rfl)]
    apply prod_congr rfl
    intro t _
    split <;> simp
  simp only [eq]
  rw [prod_comm]
  apply prod_congr rfl
  intro t _
  rw [←prod_filter,filter_mem_eq_inter,univ_inter]
  exact finsetProd_rpow _ _ (fun _ _ => hf _ _) _

theorem entropy (h : Packing c B w α) (hf : ∀ i j, 0 ≤ f i j) (hr : ∀ i, ∑ j, f i j = 1) :
    (∑ g, ∏ i, f i (c g i) ^ frequency w B i) ≤ 1 := by
  have he (g : H) : (∏ i, f i (c g i) ^ frequency w B i) ≤
      ∑ t, w t * (∏ i ∈ B t, f i (c g i)) := by
    rw [inclusion h hf]
    exact geom_mean_le_arith_mean_weighted _ _ _ (fun t _ => h.nonneg t) h.total
      (fun _ _ => prod_nonneg fun _ _ => hf _ _)
  refine (sum_le_sum (s:=univ) fun g _ => he g).trans ?_
  rw [sum_comm]
  apply le_trans _ h.total.le
  apply sum_le_sum
  intro t _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (h.nonneg t) (restricted_sum (B t) (h.det t) hf hr)

theorem bounded_sum (h : Packing c B w α) (hn : (p:ℝ)*α ≤ 1)
    (a : I → I → ℝ) (ha : ∀ i j, 0 ≤ a i j) (hu : ∀ i j, a i j ≤ 1)
    (hr : ∀ i, 1 ≤ ∑ j, a i j ^ p) :
    (∑ g, ∏ i, a i (c g i)) ≤ (∏ i, ∑ j, a i j ^ p)^α := by
  let R := fun i => ∑ j, a i j ^ p
  have hp (i) : 0 < R i := zero_lt_one.trans_le (hr i)
  let F := fun i j => a i j ^ p / R i
  have hf (i j) : 0 ≤ F i j := div_nonneg (pow_nonneg (ha _ _) _) (hp i).le
  have ht (i) : ∑ j, F i j = 1 := by
    unfold F
    rw [←sum_div]
    exact div_self (hp i).ne'
  have H (i j) : a i j ≤ F i j ^ frequency w B i * R i ^ α := by
    have he : (p:ℝ) * frequency w B i ≤ 1 :=
      (mul_le_mul_of_nonneg_left (h.bound i) (Nat.cast_nonneg _)).trans hn
    have hh := rpow_le_rpow_of_exponent_ge_of_imp (ha i j) (hu i j) he
      (by intro _ h';norm_num at h')
    rw [rpow_one,rpow_natCast_mul (ha _ _)] at hh
    have hh' := rpow_le_rpow_of_exponent_le (show 1 ≤ R i from hr i) (h.bound i)
    unfold F
    rw [div_rpow (pow_nonneg (ha _ _) _) (hp _).le]
    refine hh.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos (hp i) _)]
    exact mul_le_mul_of_nonneg_left hh' (rpow_nonneg (pow_nonneg (ha _ _) _) _)
  refine (sum_le_sum (s:=univ) (fun g _ => prod_le_prod₀
    (fun i _ => ha i (c g i)) (fun i _ => H i (c g i)))).trans ?_
  simp only [prod_mul_distrib,←sum_mul]
  rw [finsetProd_rpow univ R (fun i _ => (hp i).le)]
  exact mul_le_of_le_one_left (rpow_nonneg (prod_nonneg (fun i _ => (hp i).le)) _)
    (entropy h hf ht)

end Bases
