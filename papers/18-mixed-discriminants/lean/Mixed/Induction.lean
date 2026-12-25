module
public import Mixed.Step
public import Mixed.Scale

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Real Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rescale [Nonempty I] {a : I → ℝ} (ha : UnitRow a) :
    ∃ (c : ℝ) (b : I → ℝ), 0 ≤ c ∧ UnitRow b ∧ Certain b univ ∧
      a = c • b ∧ c * exp (value b univ) ≤ exp (value a univ) := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image univ a univ_nonempty
  rcases (ha k).1.eq_or_lt with he|hp
  · refine ⟨0,fun _ => 1,le_rfl,fun _ => ⟨zero_le_one,le_rfl⟩,⟨k,hk,rfl⟩,?_,?_⟩
    · funext j
      simpa using le_antisymm ((hm j (mem_univ _)).trans he.ge) (ha j).1
    · rw [zero_mul]; exact (exp_pos _).le
  let b (j : I) := a j / a k
  have hb : UnitRow b := fun j =>
    ⟨div_nonneg (ha j).1 hp.le,(div_le_one hp).mpr (hm j (mem_univ _))⟩
  have hs : a = a k • b := by
    funext j; simp [b]; field_simp
  refine ⟨a k,b,hp.le,hb,⟨k,hk,div_self hp.ne'⟩,hs,?_⟩
  have ht := exp_le_exp.mpr (scale hb univ hp (ha k).2)
  rw [exp_add,exp_log hp,mul_comm] at ht
  exact ht.trans_eq (congrArg (fun x => exp (value x univ)) hs.symm)

theorem family_smul (U : I → Sq I) (b : I → I → ℝ) (c : I → ℝ) :
    family U (c • b) = fun i => c i • family U b i := by
  funext i
  change rep (U i) (c i • b i) = c i • rep (U i) (b i)
  simp only [rep,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem bound_step [Nonempty I] (ih : ∀ i : I, Bound (Gone i)) : Bound I := by
  intro U a hu ha
  constructor
  · obtain ⟨i⟩ := ‹Nonempty I›
    rw [← mass_sum U a i]
    exact Finset.sum_nonneg fun k _ => (mass_bound U a hu ha ih i k).1
  choose c b hc hb hq he hf using fun i => rescale (ha i)
  have h : disc (family U a) = (∏ i, c i) * disc (family U b) := by
    rw [show a = c • b from funext he,family_smul,disc_scale]
  rw [h]
  apply (mul_le_mul_of_nonneg_left (normalized U b hu hb ih hq)
    (Finset.prod_nonneg fun i _ => hc i)).trans
  rw [amount,amount,Real.exp_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hc i) (exp_pos _).le) fun i _ => hf i

theorem bound_all (I : Type*) [Fintype I] [DecidableEq I] : Bound I := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    intro U a _ _
    simp [disc,amount,signR]
  | inr h =>
    apply bound_step
    intro i
    exact bound_all (Gone i)
termination_by Fintype.card I
decreasing_by
  exact Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)

end Mixed
