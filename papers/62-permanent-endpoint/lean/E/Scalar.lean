module
public import E.Laws

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Real
open scoped Classical
variable {F I : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Nonempty I]
  {l e f u c : ℝ} {b : Dist I} {w : I → ℝ}

omit [DecidableEq I] in
theorem one_pivot (g : Arc F c) (v : I → F) (i : I) (hv : v i ≠ 0)
    (χ : CharF F) (hχ : χ ≠ 0) (he : 0 < e) (u : e ≤ 1/2)
    (p : 0 < l) (d : 2*l ≤ 1) (pc : 0 < c) :
    mainTerm l e v {i} χ ≤ (1-c*l) * power (flat I) v χ := by
  have a : (pull χ (v i) : CharF F) ≠ 0 := by
    intro y
    apply hχ
    apply AddChar.ext
    intro z
    have x := DFunLike.congr_fun y (z/v i)
    change χ (z/v i * v i) = 1 at x
    rw [div_mul_cancel₀ _ hv] at x
    exact x
  have y := g _ a
  have r : pull χ (v i) (1:F) = χ (v i) := by change χ ((1:F)*v i) = _; rw [one_mul]
  unfold loss at y
  rw [r] at y
  have t : 256*c ≤ loss χ (v i) := y
  have z : 0 ≤ l*(1-e) := mul_nonneg p.le (by linarith)
  have m : 0 ≤ l*(1-e)*loss χ (v i) := mul_nonneg z (loss_nn _ _)
  have h : l*(1-e)*loss χ (v i) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (loss_le _ _) z) ?_
    nlinarith
  have o : atten l e v {i} χ ≤ 1-c*l := by
    rw [atten,sum_singleton,neg_mul]
    refine (mild m h).trans ?_
    have q := mul_le_mul_of_nonneg_left t z
    linarith only [q,mul_le_mul_of_nonneg_left u (mul_pos pc p).le,mul_pos pc p]
  rw [mainTerm,mul_comm (1-c*l)]
  exact mul_le_mul (pow_le_of_le_one (power_nn _ _ _) (power_le _ _ _) (by decide))
    o (exp_pos _).le (power_nn _ _ _)

theorem probe_scalar (a : Layer e l w b f u)
    (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i)) (v : I → F)
    (z : F) (hv : ∃ i, v i ≠ 0) (g : Arc F c) (pc : 0 < c) (d : 2*l ≤ 1) :
    |pr (joint p) (fun x => lin v x = z) - 1/size F| ≤
      (1-f)*(1-c*l)*(coll (flat I) v - 1/size F) + f*(coll b v - 1/size F) + u := by
  obtain ⟨i,hi⟩ := hv
  let r (χ : CharF F) := ind (χ=0)
  have t (χ : CharF F) : |probe p v z χ - r χ| ≤
      (1-f)*(1-c*l)*(power (flat I) v χ - r χ) + f*(power b v χ - r χ) + u := by
    by_cases ne : χ = 0
    · subst χ
      simpa [r,power_zero,probe_zero] using a.nonneg
    simp only [r,no ne,sub_zero]
    refine ((probe_decay p h v z χ).trans (a.split v {i} χ a.lp.le (fun j _ => le_mul_of_one_le_right a.lp.le (a.lb j)))).trans ?_
    rw [mul_assoc (1-f)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (one_pivot g v i hi χ ne (by have := a.thick;exact div_pos (by norm_num) (by linarith)) (by have := a.thick;rw [div_le_iff₀ (by linarith : 0 < e)];linarith) a.lp d pc) (sub_nonneg.mpr a.cap)) le_rfl) le_rfl
  have q : avg (fourier F) r = 1/size F := by rw [fourier_sum]; simp [r,ind]
  have y := avg_le (fourier F) t
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,avg_sub,avg_sub,mean_power,mean_power,q] at y
  have eq : avg (fourier F) (fun χ => probe p v z χ - r χ) =
      pr (joint p) (fun x => lin v x = z) - 1/size F := by
    rw [avg_sub,q,fourier_sum,probe_sum,mul_div_cancel_left₀ _ (size_pos _).ne']
  rw [← eq]
  refine le_trans ?_ y
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun χ _ => by rw [abs_mul,abs_of_nonneg ((fourier F).pos _)]
