module
public import M.Induction
public import M.Factor

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Real Spectral Finset
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I}

def rowFactor (a : I → ℝ) := √(h (t2 a) (t3 a))

def pair (a : I → ℝ) : Prop := ∃ i j, i ≠ j ∧ a i = 1/2 ∧ a j = 1/2 ∧
    ∀ k, k ≠ i → k ≠ j → a k = 0

omit [DecidableEq I] in
theorem pair_iff {a : I → ℝ} (d : Simplex a) : binaryRow a ↔ pair a := by
  classical
  constructor
  · intro h
    let s := univ.filter (fun i => a i = 1/2)
    have eq : ∑ i ∈ s, (1/2:ℝ) = 1 := by
      refine Eq.trans ?_ d.total
      unfold s
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rcases h i with e|e <;> rw [e] <;> norm_num
    rw [sum_const,nsmul_eq_mul] at eq
    have card : s.card = 2 := by exact_mod_cast (show (s.card:ℝ) = 2 by linarith)
    obtain ⟨i,j,hij,hq⟩ := card_eq_two.mp card
    have f (k : I) : a k = 1/2 ↔ k=i ∨ k=j := by
      have h' : k ∈ s ↔ k=i ∨ k=j := by rw [hq];simp
      simpa [s] using h'
    refine ⟨i,j,hij,(f i).mpr (.inl rfl),(f j).mpr (.inr rfl),?_⟩
    intro k ki kj
    exact (h k).resolve_right (fun e => ((f k).mp e).elim ki kj)
  · rintro ⟨i,j,_,hi,hj,e⟩ k
    by_cases a : k = i
    · exact .inr (a ▸ hi)
    by_cases b : k = j
    · exact .inr (b ▸ hj)
    exact .inl (e k a b)

omit [DecidableEq I] in
theorem row_sharp {a : I → ℝ} (d : Simplex a) :
    rowFactor a ≤ √2 * factor a ∧ (rowFactor a = √2 * factor a ↔ pair a) := by
  have hg : 0 < factor a := d.exp_ent ▸ exp_pos _
  have e : √(2 * factor a^2) = √2 * factor a := by rw [sqrt_mul (by norm_num),sqrt_sq hg.le]
  rw [rowFactor,← e,sqrt_inj d.hpos.le (by positivity),d.factor_bound.2,pair_iff d]
  exact ⟨sqrt_le_sqrt d.factor_bound.1,Iff.rfl⟩

theorem spectral_product {U : I → Sq I} {a : I → I → ℝ}
    (u : ∀ i, Orth (U i)) (d : ∀ i, Simplex (a i)) (e : ∀ i, A i = rep (U i) (a i)) :
    (mixed A).re ≤ ∏ i, rowFactor (a i) := by
  have p (i : I) : (A i).PosSemidef := by rw [e];exact rep_psd _ (d i).pos
  obtain ⟨_,he,hb⟩ := mixed_bound p
  have k := sqrt_le_sqrt hb
  rw [sqrt_sq he,sqrt_prod _ (fun i _ => F_nonneg (p i))] at k
  refine k.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [e,(u i).F_eq (d i)];rfl

omit [DecidableEq I] in
theorem row_product {a : I → I → ℝ} (d : ∀ i, Simplex (a i)) :
    ∏ i, rowFactor (a i) ≤ (√2)^Fintype.card I * ∏ i, factor (a i) := by
  have k := prod_le_prod₀ (s:=univ) (fun i _ => sqrt_nonneg (h (t2 (a i)) (t3 (a i))))
    (fun i _ => (row_sharp (d i)).1)
  rwa [prod_mul_distrib,prod_const,card_univ] at k

def spectrum {M : Sq I} (p : M.PosSemidef) := p.isHermitian.eigenvalues

theorem eigen_rep {M : Sq I} (s : State M) :
    Simplex (spectrum s.1) ∧ ∃ U, Orth U ∧ M = rep U (spectrum s.1) := by
  let U : Sq I := s.1.isHermitian.eigenvectorUnitary
  have u : Orth U := by
    have h : U ∈ Matrix.unitaryGroup I ℂ := s.1.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
  have e : M = rep U (spectrum s.1) := by
    simpa [rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def,spectrum]
      using s.1.isHermitian.spectral_theorem
  refine ⟨⟨s.1.eigenvalues_nonneg,?_⟩,U,u,e⟩
  apply Complex.ofReal_injective
  rw [← u.trace,← e,s.2,Complex.ofReal_one]

theorem spectral_bound (s : ∀ i, State (A i)) :
    (mixed A).re ≤ ∏ i, rowFactor (spectrum (s i).1) ∧
    ∏ i, rowFactor (spectrum (s i).1) ≤ (√2)^Fintype.card I * ∏ i, factor (spectrum (s i).1) := by
  have d i := (eigen_rep (s i)).1
  choose U u e using fun i => (eigen_rep (s i)).2
  exact ⟨spectral_product u d e,row_product d⟩
end Bethe
