module
public import AF.Gap

@[expose] public section
noncomputable section
namespace AF
open Finset Matrix Real Filter Topology
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {A : I → Sq I} {w : I → I} {v : J → I → I} {γ : J → ℝ}

theorem mixed_value (h : ∀ i, (A i).PosSemidef) (w : I → I) :
    mixed (fun i => A (w i)) = (D A w : ℂ) := by
  have hc : Continuous (fun B : I → Sq I => mixed (fun i => B (w i))) := by
    simp only [mixed_eq,disc]
    fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto A).comp (approach A))
    (((Complex.continuous_ofReal.comp (continuous_d w)).tendsto A).comp (approach A))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  obtain ⟨r,hr,he⟩ := positive_disc (fun i => perturb_pos h (t:=t) ht (w i))
  simp only [Function.comp_apply,D,mixed_eq,he,Complex.norm_real,Real.norm_of_nonneg hr.le]

theorem word_exists (α : I → ℕ) (ha : ∑ i, α i = Fintype.card I) :
    ∃ w : I → I, countAt w = α := by
  let e : I ≃ Σ i, Fin (α i) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,ha])
  refine ⟨fun i => (e i).1,?_⟩
  funext j
  let f : (Σ i, Fin (α i)) → ℕ := fun p => if p.1 = j then 1 else 0
  have hh := Equiv.sum_comp e f
  rw [Fintype.sum_sigma] at hh
  simp [f,Finset.sum_boole,apply_ite Finset.card] at hh
  exact hh

theorem count_total (w : I → I) : ∑ i, countAt w i = Fintype.card I := by
  have h := count_sum w (fun _ => 1)
  simp at h
  exact_mod_cast h

theorem weighted_log_bound [Nontrivial I] (hb : Blend w v γ) (h : ∀ i, (A i).PosSemidef)
    (hp : ∀ j, 0 < D A (v j)) :
    0 < D A w ∧ defect A w v γ ≤ (Fintype.card I:ℝ)*(15/16) := by
  have h1 := geometric_bound hb h
  have h2 : 0 < geom A v γ := by rw [geom_log hp]; exact exp_pos _
  have h3 : 0 < D A w := pos_of_mul_pos_right (h2.trans_le h1) (exp_pos _).le
  exact ⟨h3,(exp_gap hp h3).mp h1⟩

def admissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (A : Fin n → Sq (Fin n)) (w : Fin n → Fin n)
    (v : Fin m → Fin n → Fin n) (γ : Fin m → ℝ), Blend w v γ →
      (∀ i, (A i).PosSemidef) → geom A v γ ≤ exp c * D A w

def constantAF (n : ℕ) := sInf {c : ℝ | admissible n c}

theorem admissible_nonneg {n : ℕ} {c : ℝ} (h : admissible n c) : 0 ≤ c := by
  let B : Fin n → Sq (Fin n) := fun _ => 1
  have hb : Blend (id : Fin n → Fin n) (fun _ : Fin 1 => id) (fun _ => 1) :=
    ⟨fun _ => zero_le_one,by simp,fun i => by simp⟩
  have hh := h 1 B id _ _ hb (fun _ => PosDef.one.posSemidef)
  have hp : 0 < D B id := d_pos (fun _ => PosDef.one) _
  simpa [defect] using (exp_gap (fun _ => hp) hp).mp hh

theorem af_bound {n : ℕ} (hn : 2 ≤ n) : constantAF n ≤ (n:ℝ)*(15/16) := by
  let := Fin.nontrivial_iff_two_le.mpr hn
  apply csInf_le (show BddBelow {c : ℝ | admissible n c} from
    ⟨0,fun _ h => admissible_nonneg h⟩)
  intro m A w v γ hb h
  simpa using geometric_bound hb h

theorem conjecture_5_3 :
    ¬ Tendsto (fun n : ℕ => constantAF n / (n:ℝ)) atTop (𝓝 1) := by
  intro h
  have hh : (1:ℝ) ≤ 15/16 := by
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))).mpr
    rw [mul_comm]
    exact af_bound hn
  norm_num at hh
