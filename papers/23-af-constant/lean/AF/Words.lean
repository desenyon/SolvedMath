module
public import AF.Lower
public import AF.Variation
public import AF.Coefficient

@[expose] public section
noncomputable section
namespace AF
open Finset Matrix Real
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {A : I → Sq I} {w : I → I} {v : J → I → I} {γ : J → ℝ}

def countAt (w : I → I) (i : I) := (univ.filter (fun l => w l = i)).card

structure Blend (w : I → I) (v : J → I → I) (γ : J → ℝ) : Prop where
  nn : ∀ j, 0 ≤ γ j
  mass : ∑ j, γ j = 1
  mean : ∀ i, ∑ j, γ j * countAt (v j) i = countAt w i

theorem count_sum (w : I → I) (f : I → ℝ) :
    ∑ i, (countAt w i:ℝ)*f i = ∑ l, f (w l) := by
  simp only [countAt,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]
  simp

theorem blend_sum (h : Blend w v γ) (f : I → ℝ) :
    ∑ j, γ j * (∑ l, f (v j l)) = ∑ l, f (w l) := by
  simp_rw [← count_sum _ f,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← Finset.sum_mul,h.mean]

def D (A : I → Sq I) (w : I → I) := ‖mixed (fun i => A (w i))‖

theorem d_pos (h : ∀ i, (A i).PosDef) (w : I → I) : 0 < D A w := by
  obtain ⟨r,hr,he⟩ := positive_disc (fun i => h (w i))
  rw [D,mixed_eq,he,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact hr

def defect (A : I → Sq I) (w : I → I) (v : J → I → I) (γ : J → ℝ) :=
  (∑ j, γ j * log (D A (v j))) - log (D A w)

variable [Nonempty I] {M : Sq I}

theorem d_transform (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) (w : I → I) :
    (fee (fun i => A (w i)) M) * D (transform A M) w =
      Complex.normSq M.det * D A w := by
  have he : ((fee (fun i => A (w i)) M):ℂ) * disc (fun i => transform A M (w i)) =
      (Complex.normSq M.det:ℂ) * disc (fun i => A (w i)) := by
    unfold fee
    rw [Complex.ofReal_prod,← disc_scale]
    simp_rw [transform,normal_restore (congr_pos (h _) hm)]
    rw [disc_right,disc_left,det_conjTranspose,Complex.star_def,← mul_assoc,Complex.mul_conj]
  have hh := congrArg norm he
  have hn : M ≠ 0 := by intro e; simp [e] at hm
  have hp := fee_pos (fun i => h (w i)) hn
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (Complex.normSq_nonneg _)] at hh
  simpa only [D,mixed_eq] using hh

theorem log_transform (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) (w : I → I) :
    log (D (transform A M) w) = log (D A w) + log (Complex.normSq M.det) -
      ∑ i, log (tr (Mᴴ * A (w i) * M)) := by
  have hn : M ≠ 0 := by intro e; simp [e] at hm
  have hp := fee_pos (fun i => h (w i)) hn
  have hh := congrArg log (d_transform h hm w)
  rw [log_mul hp.ne' (d_pos (transform_pos h hm) w).ne',
    log_mul (Complex.normSq_pos.mpr hm).ne' (d_pos h w).ne',fee,
    log_prod (fun i _ => (trace_strict (h (w i)) hn).ne')] at hh
  linarith

theorem defect_invariant (hb : Blend w v γ) (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) :
    defect (transform A M) w v γ = defect A w v γ := by
  unfold defect
  simp_rw [log_transform h hm,mul_sub,mul_add]
  rw [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,hb.mass,
    blend_sum hb (fun i => log (tr (Mᴴ * A i * M)))]
  ring
