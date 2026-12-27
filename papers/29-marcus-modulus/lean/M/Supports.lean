module
public import M.Warp
public import M.Orbit

@[expose] public section
noncomputable section
namespace Modulus
open Real Metric Set
open scoped ComplexConjugate

def barrier (x : ℝ) (c z : ℂ) :=
  Complex.exp ((x/(1+x) : ℝ) * (2 * (z * conj c) - ((‖c‖^2 : ℝ) : ℂ))) / ((1+x : ℝ) : ℂ)

theorem barrier_norm {x : ℝ} (hx : 0 < x) (c z : ℂ) :
    ‖barrier x c z‖ = rise x (‖z‖^2 - ‖z-c‖^2) := by
  unfold barrier rise
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.norm_exp]
  congr 2
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re,two_mul,Complex.add_re,Complex.sq_norm,Complex.normSq_sub]
  ring

theorem supported_square (L : ℂ → ℂ) (hL : Differentiable ℂ L) :
    Supported (fun z => ‖L z‖^2) := by
  refine ⟨hL.continuous.norm.pow _,1,one_pos,fun z => ⟨fun w => L w ^ 2,hL.pow _,?_,?_⟩⟩
  · rw [norm_pow]
  · intro w _; rw [norm_pow]

theorem supported_warp {x : ℝ} (hx : 0 < x) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (k : ℝ) (hk : ∀ z w, ‖L w - L z‖ ≤ k * dist w z) :
    Supported (fun z => warp x (‖L z‖^2)) := by
  have ht : 0 < 1/x := by positivity
  have hp : 0 < √(1/x+1)-√(1/x) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ht.le (by linarith))
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hp (max k 0)
  refine ⟨(warp_cont hx).comp (hL.continuous.norm.pow _),δ,hδ,fun z => ?_⟩
  rcases le_total (‖L z‖^2) (1/x) with h|h
  · refine ⟨fun w => barrier x (L z) (L w),by unfold barrier; fun_prop,?_,?_⟩
    · dsimp only; rw [barrier_norm hx,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,warp_left h]
    intro w hw
    have hs : ‖L w‖ ≤ √(1/x+1) := by
      have h₀ := (Real.le_sqrt (norm_nonneg _) ht.le).mpr h
      have h₁ := mul_le_mul (le_max_left k 0) hw (dist_nonneg) (le_max_right k 0)
      linarith [norm_sub_norm_le (L w) (L z),hk z w]
    rw [barrier_norm hx]
    apply le_trans _ (rise_le_warp hx ((Real.le_sqrt (norm_nonneg _) (by positivity)).mp hs))
    unfold rise
    gcongr
    exact sub_le_self _ (sq_nonneg _)
  · have e (w : ℂ) : ‖(warpSlope x : ℂ) * L w ^ 2‖ = warpSlope x * ‖L w‖^2 := by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (warpSlope_pos hx)]
    exact ⟨fun w => (warpSlope x : ℂ) * L w ^ 2, by fun_prop,
      (e z).trans (warp_right hx h).symm,fun w _ => (e w).trans_le (warpSlope_le_warp hx _)⟩

theorem supported_prod {K : Type} (s : Finset K) (F : K → ℂ → ℝ)
    (h : ∀ i ∈ s, Supported (F i)) : Supported (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨continuous_const,1,one_pos, fun _ => ⟨fun _ => 1,differentiable_const _,norm_one,
      fun _ _ => norm_one.le⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

end Modulus
