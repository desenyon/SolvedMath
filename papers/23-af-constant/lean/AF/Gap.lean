module
public import AF.Words
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace AF
open Finset Matrix Real Filter Topology
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {A : I → Sq I} {w : I → I} {v : J → I → I} {γ : J → ℝ}

theorem upper_log (h : ∀ i, (A i).PosDef) (ht : ∀ i, tr (A i) = 1) (w : I → I) :
    log (D A w) ≤ ∑ i, charge (A (w i)) := by
  obtain ⟨r,he,hp,hr⟩ := upper I _ (fun i => h (w i)) (fun i => ht (w i))
  rw [D,mixed_eq,he,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (log_le_iff_le_exp hp).mpr hr

omit [DecidableEq I] in
theorem penalty_gap (B : Sq I) : charge B - (-1 + purity B/4) ≤ 15/16 := by
  have hp : 0 ≤ purity B := by
    rw [purity_sum]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg _
  unfold charge; linarith

theorem balanced_gap [Nontrivial I] (hb : Blend w v γ) (h : ∀ i, (A i).PosDef)
    (ht : ∀ i, tr (A i) = 1) (hs : ∑ i, A (w i) = 1) :
    defect A w v γ ≤ (Fintype.card I:ℝ)*(15/16) := by
  have h1 : ∑ j, γ j * log (D A (v j)) ≤ ∑ i, charge (A (w i)) := by
    rw [← blend_sum hb (fun i => charge (A i))]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (upper_log h ht _) (hb.nn _)
  have h2 : ∑ i, (-1 + purity (A (w i))/4) ≤ log (D A w) := by
    apply (le_log_iff_exp_le (d_pos h w)).mpr
    rw [D,mixed_eq]
    exact (lower (fun i => h (w i)) (fun i => ht (w i)) hs).trans (Complex.re_le_norm _)
  apply (sub_le_sub h1 h2).trans
  rw [← sum_sub_distrib]
  simpa using sum_le_sum (s:=univ) (fun i _ => penalty_gap (A (w i)))

theorem pd_gap [Nontrivial I] (hb : Blend w v γ) (h : ∀ i, (A i).PosDef) :
    defect A w v γ ≤ (Fintype.card I:ℝ)*(15/16) := by
  obtain ⟨M,hm,hs⟩ := scaling (fun i => h (w i))
  rw [← defect_invariant hb h hm]
  exact balanced_gap hb (transform_pos h hm) (transform_trace h hm) hs

def geom (A : I → Sq I) (v : J → I → I) (γ : J → ℝ) :=
  ∏ j, (D A (v j)) ^ (γ j)

theorem geom_log (h : ∀ j, 0 < D A (v j)) (γ : J → ℝ) :
    geom A v γ = exp (∑ j, γ j * log (D A (v j))) := by
  rw [geom,exp_sum]
  exact prod_congr rfl fun j _ => by rw [rpow_def_of_pos (h j),mul_comm]

theorem exp_gap {c : ℝ} (h : ∀ j, 0 < D A (v j)) (hw : 0 < D A w) :
    geom A v γ ≤ exp c * D A w ↔ defect A w v γ ≤ c := by
  rw [geom_log h,defect,sub_le_iff_le_add,← exp_le_exp (y:=c+_),exp_add,exp_log hw]

theorem continuous_d (w : I → I) : Continuous (fun B : I → Sq I => D B w) := by
  simp only [D,mixed_eq,disc]
  fun_prop

theorem continuous_geom (v : J → I → I) (hγ : ∀ j, 0 ≤ γ j) :
    Continuous (fun B : I → Sq I => geom B v γ) := by
  exact continuous_finsetProd _ (fun j _ => (continuous_d (v j)).rpow_const
    (fun _ => Or.inr (hγ _)))

def perturb (A : I → Sq I) (t : ℝ) (i : I) := (t:ℂ) • (1 : Sq I) + A i

omit [Fintype I] in
theorem approach (A : I → Sq I) :
    Tendsto (perturb A) (𝓝[>] 0) (𝓝 A) := by
  have hc : Continuous (perturb A) := by unfold perturb; fun_prop
  have hz : perturb A 0 = A := by ext; simp [perturb]
  simpa only [hz] using
    (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto

omit [Fintype I] in
theorem perturb_pos (h : ∀ i, (A i).PosSemidef) {t : ℝ} (ht : 0 < t) (i : I) :
    (perturb A t i).PosDef :=
  (PosDef.one.smul (show (0:ℂ) < t by simp [ht])).add_posSemidef (h i)

theorem geometric_bound [Nontrivial I] (hb : Blend w v γ) (h : ∀ i, (A i).PosSemidef) :
    geom A v γ ≤ exp ((Fintype.card I:ℝ)*(15/16)) * D A w := by
  apply le_of_tendsto_of_tendsto
    (((continuous_geom v hb.nn).tendsto A).comp (approach A))
    (tendsto_const_nhds.mul (((continuous_d w).tendsto A).comp (approach A)))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hp := perturb_pos h (t:=t) ht
  exact (exp_gap (fun j => d_pos hp (v j)) (d_pos hp w)).mpr (pd_gap hb hp)
