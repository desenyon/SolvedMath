module
public import M.Theorem

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Real Spectral Finset
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I]

def test (a p : I → ℝ) := exp (∑ i, (p i*(log (a i)-log (p i)) + (1-p i)*log (1-p i)))

def scores (a : I → ℝ) : Set ℝ :=
  {r | r = 0 ∨ ∃ p, Simplex p ∧ (∀ i, a i = 0 → p i = 0) ∧ r = test a p}

def beta (a : I → ℝ) := sSup (scores a)

theorem test_bound (a : I → ℝ) {p : I → ℝ} (d : Simplex p) :
    test a p ≤ exp (∑ i, (|log (a i)|+1)) := by
  refine exp_le_exp.mpr (sum_le_sum fun i _ => ?_)
  have k := d.pos i
  have e := d.le i
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr e)
    (log_nonpos (sub_nonneg.mpr e) (show 1-p i ≤ 1 by linarith))
  have hl : p i*log (a i) ≤ |log (a i)| := by
    have h0 := abs_nonneg (log (a i))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) k).trans (mul_le_of_le_one_left h0 e)
  rcases k.eq_or_lt with l|l
  · rw [← l];simp;linarith [abs_nonneg (log (a i))]
  have g := log_le_sub_one_of_pos (inv_pos.mpr l)
  rw [log_inv] at g
  have u := mul_le_mul_of_nonneg_left g k
  rw [mul_sub,mul_inv_cancel₀ l.ne'] at u
  linarith only [k,u,h,hl]

theorem scores_bdd (a : I → ℝ) : BddAbove (scores a) := by
  refine ⟨exp (∑ i, (|log (a i)|+1)),?_⟩
  rintro y (rfl|⟨p,d,_,rfl⟩)
  · exact (exp_pos _).le
  exact test_bound a d

theorem beta_nonneg (a : I → ℝ) : 0 ≤ beta a :=
  le_csSup (scores_bdd a) (Or.inl rfl)

theorem beta_lower (a : I → ℝ) {p : I → ℝ} (d : Simplex p)
    {s : ℝ} (hp : 0 < s) (e : ∀ i, a i = s*p i) : s*factor p ≤ beta a := by
  have h (i : I) : p i*(log (a i)-log (p i)) = p i*log s := by
    rcases (d.pos i).eq_or_lt with g|g
    · simp [← g]
    rw [e i,log_mul hp.ne' g.ne',add_sub_cancel_right]
  apply le_csSup (scores_bdd a)
  refine Or.inr ⟨p,d,fun i hi => ?_,?_⟩
  · rw [e i] at hi;exact (mul_eq_zero.mp hi).resolve_left hp.ne'
  · unfold test
    simp_rw [h]
    rw [sum_add_distrib,← sum_mul,d.total,one_mul,exp_add,exp_log hp,← d.exp_ent];rfl

theorem beta_two :
    beta (fun _ : Bool => (1:ℝ)/2) ≤ 1/2 := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro y (rfl|⟨p,d,_,rfl⟩)
  · norm_num
  have e := d.total
  rw [Fintype.sum_bool] at e
  rw [test,Fintype.sum_bool,show 1-p true=p false by linarith,
    show 1-p false=p true by linarith]
  apply le_of_eq
  conv_rhs => rw [← exp_log (by norm_num : (0:ℝ)<1/2)]
  congr 1
  linarith only [congrArg (fun t : ℝ => t*log (1/2)) e]

variable [DecidableEq I] {M : Sq I} {A : I → Sq I}

theorem spectral_decomp (p : M.PosSemidef) :
    ∃ U, Orth U ∧ M = rep U (spectrum p) := by
  let U : Sq I := p.isHermitian.eigenvectorUnitary
  refine ⟨U,?_,?_⟩
  · have h : U ∈ Matrix.unitaryGroup I ℂ := p.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
  simpa [rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def,spectrum]
    using p.isHermitian.spectral_theorem

theorem beta_row (p : M.PosSemidef) : √(F M) ≤ √2 * beta (spectrum p) := by
  by_cases ez : M = 0
  · conv_lhs => rw [ez,F_zero,sqrt_zero]
    exact mul_nonneg (by positivity) (beta_nonneg _)
  let s := rt M
  have hs : 0 < s := lt_of_le_of_ne (Complex.nonneg_iff.mp p.trace_nonneg).1
    (fun k => ez (p.trace_eq_zero_iff.mp (by unfold s at k; rw [← trace_cast p,← k,Complex.ofReal_zero])))
  obtain ⟨U,u,e⟩ := spectral_decomp p
  let a := spectrum p
  let z := fun i => a i/s
  have tot : ∑ i, a i = s := by
    change _ = M.trace.re
    conv_rhs => rw [e,u.trace,Complex.ofReal_re]
  have d : Simplex z := ⟨fun i => div_nonneg (p.eigenvalues_nonneg i) hs.le,
    by unfold z;rw [← sum_div,tot,div_self hs.ne']⟩
  have eq (i : I) : a i = s*z i := (mul_div_cancel₀ _ hs.ne').symm
  have f : M = (s:ℂ) • rep U z := by
    refine e.trans ?_
    rw [rep_sum,rep_sum,Finset.smul_sum]
    exact sum_congr rfl fun j _ => by rw [smul_smul,← Complex.ofReal_mul,← eq]
  conv_lhs => rw [f,F_scale _ hs,u.F_eq d,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  calc
    _ ≤ s*(√2 * factor z) := mul_le_mul_of_nonneg_left (row_sharp d).1 hs.le
    _ = √2*(s*factor z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (beta_lower a d hs eq) (by positivity)

def values (p : ∀ i, (A i).PosSemidef) : Set ℝ :=
  {r | ∃ S : Sq I, S.det = 1 ∧ r = ∏ i, beta (spectrum ((p i).conjTranspose_mul_mul_same S))}

def capacity (p : ∀ i, (A i).PosSemidef) := sInf (values p)

theorem capacity_bound (p : ∀ i, (A i).PosSemidef) :
    (mixed A).re ≤ (√2)^Fintype.card I * capacity p := by
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (√2)^Fintype.card I)]
  refine le_csInf (s:=values p) ⟨_,1,det_one,rfl⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  let B := fun i => Sᴴ*A i*S
  have h (i : I) : (B i).PosSemidef := (p i).conjTranspose_mul_mul_same _
  have he : mixed B = mixed A := by
    rw [mixed_eq,mixed_eq]
    unfold B
    rw [disc_right,disc_left,det_conjTranspose,hS,star_one,one_mul,one_mul]
  obtain ⟨_,hp,hb⟩ := mixed_bound h
  rw [div_le_iff₀ (by positivity),← he]
  have g := sqrt_le_sqrt hb
  rw [sqrt_sq hp,sqrt_prod _ (fun i _ => F_nonneg (h i))] at g
  have l := prod_le_prod₀ (s:=univ) (fun i _ => sqrt_nonneg (F (B i))) (fun i _ => beta_row (h i))
  rw [prod_mul_distrib,prod_const,card_univ,mul_comm] at l
  exact g.trans l
end Bethe
