import Frontiers.Reflection
/-! A finite simple witness for the common lower bound. -/
noncomputable section
namespace Cube
open Stars Finset Real
variable (C : Type) [Fintype C] [DecidableEq C]

theorem witness (d : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Host V E), Fintype.card V = 2^d ∧ 2*Fintype.card E = d*Fintype.card V ∧
      ∀ f : (C → ℕ) → ℝ, (∀ a, 0 ≤ f a) →
        total f d ^ Fintype.card V ≤ (Fintype.card C:ℝ)^Fintype.card E * Z G f := by
  induction d with
  | zero =>
    let G : Host Unit Empty := ⟨Empty.elim,Empty.elim,fun e => e.elim,fun e => e.elim⟩
    refine ⟨Unit,Empty,inferInstance,inferInstance,inferInstance,inferInstance,G,by simp,by simp,?_⟩
    intro f _
    have z (x : Fin 0 → C) : hist x = 0 := by funext i;simp [hist]
    have b (x : Empty → C) (i : Unit) : counts G x i = 0 := by funext j;simp [counts]
    simp [total,Z,z,b,Fintype.sum_unique]
  | succ d ih =>
    obtain ⟨V,E,hV,v,hE,e,G,u,a,b⟩ := ih
    refine ⟨V ⊕ V,V ⊕ E ⊕ E,inferInstance,inferInstance,inferInstance,inferInstance,
      double G,?_,?_,?_⟩
    · rw [Fintype.card_sum,u,pow_succ];ring
    · simp only [Fintype.card_sum];nlinarith
    intro f hf
    have m (x) : 0 ≤ marginal f x := sum_nonneg fun c _ => hf _
    have t : 0 ≤ total (marginal f) d := sum_nonneg fun x _ => m _
    have w := pow_le_pow_left₀ (pow_nonneg t _) (b _ m) 2
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,integrate,pow_add,← sq]
    refine w.trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (doubling G f) (by positivity :
      0 ≤ ((Fintype.card C:ℝ)^Fintype.card E)^2)).trans_eq ?_
    rw [pow_add,pow_add];ring

def W (k d : ℕ) := (univ.filter (fun x : Fin d → C => ∀ c, hist x c ≤ k)).card
def allowed (k : ℕ) (a : C → ℕ) : ℝ := if ∀ c, a c ≤ k then 1 else 0
lemma total_allowed (k d : ℕ) : total (allowed C k) d = W C k d := by
  simp [total,allowed,W]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
lemma Z_allowed (G : Host V E) (k : ℕ) :
    Z G (allowed C k) = (Palette.count C k G:ℝ) := by
  have h (x : E → C) : (∀ i c, counts G x i c ≤ k) ↔ Palette.valid C k G x := by
    simp [Palette.valid,counts_card]
  simp only [Z,allowed,Fintype.prod_boole]
  simp [h,Palette.count]

theorem finite_lower (k d : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Host V E), Fintype.card V = 2^d ∧
      ((W C k d:ℝ)/(√(Fintype.card C:ℝ))^d)^Fintype.card V ≤ (Palette.count C k G:ℝ) := by
  obtain ⟨V,E,v,a,e,b,G,n,m,h⟩ := witness C d
  refine ⟨V,E,v,a,e,b,G,n,?_⟩
  have t := h (allowed C k) (fun _ => by unfold allowed;split <;> norm_num)
  rw [total_allowed,Z_allowed] at t
  rw [div_pow,← pow_mul,← m,pow_mul,sq_sqrt (by positivity)]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rw [mul_comm];exact t)

theorem common_lower [Nonempty C] (k d : ℕ) :
    (W C k d:ℝ)/(√(Fintype.card C:ℝ))^d ≤ Palette.B C k := by
  obtain ⟨V,E,v,a,e,b,G,n,m⟩ := finite_lower C k d
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by rw [n];positivity)
  have p : (Fintype.card V:ℝ) ≠ 0 := by positivity
  have h := Real.rpow_le_rpow (by positivity) m (show 0 ≤ 1/(Fintype.card V:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel p,Real.rpow_one] at h
  exact h.trans (Palette.graph_le C k G)
end Cube
