module
public import AF.Maximum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Complex Filter Topology
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Sq I} {U M : Sq I}

theorem slope_one (v : I → ℝ) (h : ∀ t : ℝ, t ≠ 0 →
    t*t ≤ ∏ i, (1+(t*t-1)*v i)) : ∑ i, v i = 1 := by
  let f := fun i t => 1+(t*t-1)*v i
  have hr : HasDerivAt (fun t : ℝ => t*t) 2 1 := by
    simpa [one_add_one_eq_two] using (hasDerivAt_id' (1:ℝ)).fun_mul (hasDerivAt_id' (1:ℝ))
  have hf (i) : HasDerivAt (f i) (2*v i) 1 :=
    ((hr.sub_const 1).mul_const (v i)).const_add 1
  have hg : HasDerivAt (fun t => ∏ i, f i t) (∑ i, 2*v i) 1 := by
    simpa [f] using HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => hf i)
  have hl : IsLocalMin (fun t => (∏ i, f i t)-t*t) 1 := by
    filter_upwards [eventually_ne_nhds (show (1:ℝ) ≠ 0 from one_ne_zero)] with t ht
    simpa [f] using sub_nonneg.mpr (h t ht)
  have hh := hl.hasDerivAt_eq_zero (hg.sub hr)
  rw [← Finset.mul_sum] at hh
  linarith

def stretch (U : Sq I) (j : I) (t : ℝ) :=
  U * diagonal (fun k => if k=j then (t:ℂ) else 1)

theorem stretch_det (hu : Orth U) (j : I) (t : ℝ) :
    normSq (stretch U j t).det = t*t := by
  have he : normSq U.det = 1 := by
    have hh := congrArg Matrix.det (show Uᴴ * U = 1 from hu)
    rw [det_mul,det_conjTranspose,star_def,mul_comm,mul_conj,det_one] at hh
    exact ofReal_eq_one.mp hh
  simp [stretch,det_mul,det_diagonal,map_mul,he,normSq_ofReal]

theorem stretch_tr (hu : Orth U) (j : I) (t : ℝ) (hM : tr M = 1) :
    tr ((stretch U j t)ᴴ * M * stretch U j t) =
      1 + (t*t-1)*ev U j M := by
  let d (k : I) := if k=j then (t:ℂ) else 1
  have he : (stretch U j t)ᴴ * M * stretch U j t =
      (diagonal d)ᴴ * (Uᴴ * M * U) * diagonal d := by
    simp [stretch,d,Matrix.mul_assoc]
  conv_rhs => lhs; rw [← hM,← tr_congr hu M,tr_sum]
  rw [he,tr_sum,← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ (fun i => ((Uᴴ * M * U) i i).re) (mem_univ j)]
  have hh : (∑ i ∈ univ.erase j, (((diagonal d)ᴴ * (Uᴴ * M * U) * diagonal d) i i).re) =
      ∑ i ∈ univ.erase j, ((Uᴴ * M * U) i i).re := by
    apply sum_congr rfl
    intro k hk
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,d,ne_of_mem_erase hk]
  rw [hh]
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul,d,ev]
  ring

theorem balance [Nonempty I] (h : ∀ i, (A i).PosDef) (ht : ∀ i, tr (A i) = 1)
    (hop : ∀ N : Sq I, N.det ≠ 0 → normSq N.det ≤ fee A N) :
    ∑ i, A i = 1 := by
  obtain ⟨V,b,hv,_,he⟩ := spectral_pos (pos_total h)
  have hb (j) : b j = 1 := by
    rw [← ev_own hv b j,← he,ev_sum]
    apply slope_one
    intro t ht'
    have hn : (stretch V j t).det ≠ 0 := by
      intro e
      have hq := stretch_det hv j t
      rw [e,map_zero] at hq
      exact mul_ne_zero ht' ht' hq.symm
    have hh := hop _ hn
    rw [stretch_det hv,fee] at hh
    apply hh.trans
    exact le_of_eq (prod_congr rfl (fun i _ => stretch_tr hv j t (ht i)))
  rw [he]
  simp [herm,rep,hb,diagonal_one,hv.rev]

theorem scaling [Nonempty I] (h : ∀ i, (A i).PosDef) :
    ∃ M : Sq I, M.det ≠ 0 ∧ ∑ i, transform A M i = 1 := by
  obtain ⟨M,hm,ho⟩ := maximize h
  exact ⟨M,hm,balance (transform_pos h hm) (transform_trace h hm) (optimal h hm ho)⟩
