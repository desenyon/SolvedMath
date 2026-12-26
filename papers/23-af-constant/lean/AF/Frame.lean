module
public import AF.Spectral

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Complex
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A U V : Sq I}

theorem spectral_pos (h : A.PosDef) : ∃ (U : Sq I) (a : I → ℝ), Orth U ∧
    (∀ i, 0 < a i) ∧ A = herm U a := by
  let U : Sq I := h.isHermitian.eigenvectorUnitary
  have he : Orth U := by
    have hv : U ∈ Matrix.unitaryGroup I ℂ := h.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  refine ⟨U,h.isHermitian.eigenvalues,he,h.eigenvalues_pos,?_⟩
  simpa [herm,rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.isHermitian.spectral_theorem

theorem pos_total [Nonempty I] {B : I → Sq I} (h : ∀ i, (B i).PosDef) :
    (∑ i, B i).PosDef := by
  have g (s : Finset I) (hs : s.Nonempty) : (∑ i ∈ s, B i).PosDef := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      rw [sum_insert hi]
      rcases s.eq_empty_or_nonempty with he|he
      · simpa [he] using h i
      exact (h i).add (ih he)
  exact g _ univ_nonempty

theorem pos_rot (ha : A.PosDef) (hu : Orth U) : (Uᴴ * A * U).PosDef := by
  apply ha.conjTranspose_mul_mul_same
  intro x y h
  simpa [mulVec_mulVec,show Uᴴ * U = 1 from hu] using congrArg (fun v => Uᴴ *ᵥ v) h

def ev (U : Sq I) (j : I) (A : Sq I) := (Uᴴ * A * U) j j |>.re
def overlap (U V : Sq I) (j l : I) := normSq ((Uᴴ * V) j l)

theorem ev_pos (ha : A.PosDef) (hu : Orth U) (j : I) : 0 < ev U j A :=
  (Complex.pos_iff.mp (pos_rot ha hu).diag_pos).1

omit [DecidableEq I] in
theorem ev_eq (A : Sq I) {j l : I} (h : U.col j = V.col l) :
    ev U j A = ev V l A := by
  have hh : ∀ i, U i j = V i l := fun i => congrFun h i
  simp [ev,Matrix.mul_apply,hh]

theorem ev_own (hu : Orth U) (a : I → ℝ) (j : I) :
    ev U j (herm U a) = a j := by simp [ev,herm_diag hu]

omit [DecidableEq I] in
theorem ev_sum (B : I → Sq I) (U : Sq I) (j : I) :
    ev U j (∑ i, B i) = ∑ i, ev U j (B i) := by
  simp [ev,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]

theorem ev_expand (U V : Sq I) (a : I → ℝ) (j : I) :
    ev U j (herm V a) = ∑ l, overlap U V j l * a l := by
  unfold ev herm
  rw [rep_congr,rep,Matrix.mul_apply,re_sum]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal,conjTranspose_apply,star_def,mul_right_comm,mul_conj,
    ← ofReal_mul,ofReal_re]
  rfl

omit [DecidableEq I] in
theorem overlap_comm (U V : Sq I) (j l : I) :
    overlap U V j l = overlap V U l j := by
  have he : Vᴴ * U = (Uᴴ * V)ᴴ := by simp
  unfold overlap
  rw [he,conjTranspose_apply,star_def,normSq_conj]

theorem overlap_sum (hu : Orth U) (hv : Orth V) (j : I) :
    ∑ l, overlap U V j l = 1 := by
  have h := ev_expand U V (fun _ => 1) j
  have he : herm V (fun _ => 1) = herm U (fun _ => 1) := by
    simp [herm,rep,diagonal_one,hu.rev,hv.rev]
  rw [he,ev_own hu] at h
  simpa using h.symm

theorem inverse_total {B W : I → Sq I} {a : I → I → ℝ}
    (hB : ∀ i, (B i).PosDef) (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 ≤ a i j)
    (he : ∀ i, B i = herm (W i) (a i)) [Nonempty I] :
    ∑ i, ∑ j, a i j / ev (W i) j (∑ l, B l) ≤ Fintype.card I := by
  obtain ⟨V,v,hv,hp,hV⟩ := spectral_pos (pos_total hB)
  have h₁ (i j : I) : a i j / ev (W i) j (∑ l, B l) ≤
      ∑ l, overlap (W i) V j l * a i j / v l := by
    have g := inv_average (overlap (W i) V j) v
      (ev_pos (pos_total hB) (hW i) j) (fun _ => normSq_nonneg _)
      (overlap_sum (hW i) hv j) hp (by rw [hV,ev_expand])
    apply le_trans (le_of_eq (show _ = a i j * (1 / ev (W i) j (∑ l, B l)) by ring))
    apply (mul_le_mul_of_nonneg_left g (ha i j)).trans
    rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun l _ => by ring)
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h₁ i j)))
  have h₂ (l : I) : (∑ i, ∑ j, overlap (W i) V j l * a i j) = v l := by
    rw [← ev_own hv v l,← hV, ev_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [he i,ev_expand]
    exact sum_congr rfl fun j _ => by rw [overlap_comm]
  simp_rw [div_eq_mul_inv]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,h₂]
  simp [(hp _).ne']
