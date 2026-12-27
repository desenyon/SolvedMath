module
public import M.Mirror

@[expose] public section
noncomputable section
namespace Transposition
open Real MeasureTheory Finset Modulus

def Bound (f : ℂ → ℝ) (A : ℝ) : Prop :=
  ∃ g : ℂ → ℝ, Integrable g ∧ (∀ᵐ z, f z ≤ g z) ∧ (∫ z, g z) ≤ A

namespace Bound
variable {f g : ℂ → ℝ} {A B : ℝ}

theorem direct (hi : Integrable f) : Bound f (∫ z, f z) :=
  ⟨f,hi,Filter.Eventually.of_forall fun _ => le_rfl,le_rfl⟩

theorem add (h : Bound f A) (k : Bound g B) : Bound (fun z => f z + g z) (A+B) := by
  obtain ⟨a,i,u,v⟩ := h
  obtain ⟨b,j,w,x⟩ := k
  refine ⟨fun z => a z + b z,i.add j,?_,?_⟩
  · filter_upwards [u,w] with z ha hb using add_le_add ha hb
  · rw [integral_add i j]; exact add_le_add v x

theorem scale (h : Bound f A) {c : ℝ} (hc : 0 ≤ c) : Bound (fun z => c*f z) (c*A) := by
  obtain ⟨a,i,u,v⟩ := h
  refine ⟨_,i.const_mul c,?_,?_⟩
  · filter_upwards [u] with z ha using mul_le_mul_of_nonneg_left ha hc
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left v hc

theorem mono (h : Bound f A) (k : ∀ᵐ z, g z ≤ f z) (h' : A ≤ B) : Bound g B := by
  obtain ⟨a,i,u,v⟩ := h
  exact ⟨a,i,k.and u |>.mono fun z hz => hz.1.trans hz.2,v.trans h'⟩

theorem integral (h : Bound f A) (hi : Integrable f) : (∫ z, f z) ≤ A := by
  obtain ⟨a,i,u,v⟩ := h
  exact (integral_mono_ae hi i u).trans v

end Bound

variable {I : Type} [Fintype I]
theorem gaps_ae (a : I → ℂ) : ∀ᵐ z, ∀ i, 0 < gaps a z i := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [volume.ae_ne (a i)] with z hz
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _

theorem mass_pos (p : ℂ → ℂ) (z : ℂ) : 0 ≤ mass p z :=
  mul_nonneg (bell_pos _).le (sq_nonneg _)

theorem jumps_bound (a : I → ℂ) (hi : Integrable (mass (roots a))) {t : ℝ} (ht : 0 < t) :
    Bound (fun z => mass (roots a) z * jumps t (gaps a z)) (t * ∫ z, mass (roots a) z) := by
  have hc : Continuous (mass (roots a)) := by unfold mass roots; fun_prop
  obtain ⟨i,e⟩ := orbit_law hc hi √t
  refine ⟨fun z => (t-1)*mass (roots a) z + orbit (mass (roots a)) √t z,(hi.const_mul (t-1)).add i,?_,?_⟩
  · filter_upwards [gaps_ae a] with z hd
    have u := mirror_bound a hd ht
    have v : mass (roots a) z * exp (jumps t (gaps a z) - t) ≤ orbit (mass (roots a)) √t z := by
      rw [exp_sub,←mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm _ (exp t)]
      exact u
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (jumps t (gaps a z) - t))
      (mass_pos (roots a) z)
    linarith only [h,v]
  · rw [integral_add (hi.const_mul _) i,integral_const_mul,e]
    exact le_of_eq (by ring)

end Transposition
