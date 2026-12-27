module
public import M.Variational
public import M.Blocks
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Spectral Real
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type*} [Fintype I] [DecidableEq I] {M : Sq I}

theorem half_support (s : State M) (e : M^2 = ((1/2:ℝ):ℂ) • M) :
    binaryRow (spectrum s.1) := by
  let a := spectrum s.1
  obtain ⟨U,u,g⟩ := spectral_decomp s.1
  intro i
  have x : rt (M*proj (U.col i)) = a i := by
    conv_lhs => rw [g]
    simpa using u.own a i 1
  have y : rt (M^2*proj (U.col i)) = a i^2 := by
    conv_lhs => rw [g]
    exact u.own a i 2
  rw [e,Matrix.smul_mul] at y
  have h : (1/2:ℝ)*a i = a i^2 := by
    rw [← y,← x]
    simp [rt,trace_smul]
  change a i = 0 ∨ a i = 1/2
  exact (mul_eq_zero.mp (show a i*(a i-1/2)=0 by linarith)).imp_right sub_eq_zero.mp

omit [DecidableEq I] in
theorem half_factor {a : I → ℝ} (d : Simplex a) (b : binaryRow a) : factor a = 1/2 := by
  have he : ent a = log (1/2) := by
    calc
      _ = ∑ i, a i*log (1/2) := by
        apply sum_congr rfl
        intro i _
        rcases b i with h|h
        · simp [h]
        rw [h,show (1:ℝ)-1/2=1/2 by norm_num]
      _ = _ := by rw [← sum_mul,d.total,one_mul]
  rw [← d.exp_ent,he,exp_log (by norm_num)]

theorem blocks_spectrum (i : I × Bool) :
    factor (spectrum (blocks_state i).1) = 1/2 := by
  apply half_factor (eigen_rep (blocks_state i)).1
  apply half_support (blocks_state i)
  unfold diagTuple
  rw [sq,diagonal_mul_diagonal]
  ext j k
  by_cases e : j = k
  · subst k
    simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,blocks]
    split <;> norm_num
  simp [e]

theorem even_sharp (I : Type*) [Fintype I] [DecidableEq I] :
    (mixed (diagTuple (blocks I))).re =
      (√2)^Fintype.card (I × Bool) * ∏ i : I × Bool, factor (spectrum (blocks_state i).1) := by
  rw [blocks_attain]
  simp only [blocks_spectrum,blocks_factor]

def twin : Bool → Sq Bool := diagTuple (fun _ _ => 1/2)

theorem twin_eq (i : Bool) : twin i = ((1/2:ℝ):ℂ) • (1 : Sq Bool) := by
  ext j k
  by_cases e : j = k
  · subst k;simp [twin,diagTuple]
  simp [twin,diagTuple,e]

theorem twin_state (i : Bool) : State (twin i) := by
  have u : Orth (1 : Sq Bool) := by simp [Orth]
  have d : Simplex (fun _ : Bool => (1:ℝ)/2) := by
    exact ⟨fun _ => by norm_num,by norm_num [Fintype.sum_bool]⟩
  simpa [twin,diagTuple,rep] using u.state d

theorem twin_disc : (mixed twin).re = 1/2 := by
  rw [twin,diagonal_formula,Complex.ofReal_re]
  norm_num [Fintype.card_perm,Nat.factorial]

theorem twin_spec (i : Bool) {M : Sq Bool} (h : M=twin i) (p : M.PosSemidef) :
    spectrum p = fun _ => (1:ℝ)/2 := by
  obtain ⟨U,u,e⟩ := spectral_decomp p
  funext k
  have w : rt (M * proj (U.col k)) = spectrum p k := by
    conv_lhs => rw [e]
    simpa using u.own (spectrum p) k 1
  rw [← w,h,twin_eq,Matrix.smul_mul,Matrix.one_mul,rt,trace_smul,(u.axis k).trace,
    smul_eq_mul,mul_one,Complex.ofReal_re]

theorem twin_capacity : capacity (fun i => (twin_state i).1) = 1/4 := by
  let p := fun i => (twin_state i).1
  have he : 1/4 ≤ capacity p := by
    have h := capacity_bound p
    rw [twin_disc,Fintype.card_bool,sq_sqrt (by norm_num)] at h
    linarith
  have hb : BddBelow (values p) := by
    refine ⟨0,?_⟩
    rintro _ ⟨S,_,rfl⟩
    exact prod_nonneg fun _ _ => beta_nonneg _
  have e (i : Bool) : spectrum ((p i).conjTranspose_mul_mul_same (1 : Sq Bool)) =
      fun _ => (1:ℝ)/2 := twin_spec i (by simp) _
  refine le_antisymm (le_trans (csInf_le hb (show
    ∏ i, beta (spectrum ((p i).conjTranspose_mul_mul_same (1 : Sq Bool))) ∈ values p
      from ⟨1,det_one,rfl⟩)) ?_) he
  simp only [e,prod_const,card_univ,Fintype.card_bool]
  exact (pow_le_pow_left₀ (beta_nonneg _) beta_two 2).trans (by norm_num)
end Bethe
