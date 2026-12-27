module
public import M.Axis
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Spectral Function
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I}

def objective (A : I → Sq I) := (disc A).re^2/(∏ i, F (A i))

structure Peak (A : I → Sq I) : Prop where
  state : ∀ i, State (A i)
  best : ∀ B : I → Sq I, (∀ i, State (B i)) → objective B ≤ objective A

theorem compact_orth (I : Type*) [Fintype I] [DecidableEq I] :
    IsCompact {U : Sq I | Orth U} := by
  have h : IsCompact {x : I → I → ℂ | ∀ i j, x i j ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hh : Continuous (Matrix.of : (I → I → ℂ) → Sq I) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  apply (h.image hh).of_isClosed_subset
  · exact isClosed_eq (show Continuous (fun U : Sq I => Uᴴ * U) by fun_prop) continuous_const
  · intro U hu
    refine ⟨fun i j => U i j,?_,rfl⟩
    change Orth U at hu
    intro i j
    have he := (hu.simplex i).le j
    rw [weights,Complex.normSq_eq_norm_sq] at he
    simp only [Metric.mem_closedBall,dist_zero_right]
    nlinarith

omit [DecidableEq I] in
theorem compact_simplex (I : Type*) [Fintype I] :
    IsCompact {a : I → ℝ | Simplex a} := by
  have h : IsCompact {a : I → ℝ | ∀ i, a i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have he : IsClosed {a : I → ℝ | ∑ i, a i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have e : {a : I → ℝ | Simplex a} = {a | ∀ i, a i ∈ Set.Icc (0:ℝ) 1} ∩
      {a : I → ℝ | ∑ i, a i = 1} := by
    ext a
    exact ⟨fun (d : Simplex a) => ⟨fun i => ⟨d.pos i,d.le i⟩,d.total⟩,
      fun k => ⟨fun i => (k.1 i).1,k.2⟩⟩
  rw [e];exact h.inter_right he

theorem compact_state (I : Type*) [Fintype I] [DecidableEq I] :
    IsCompact {A : Sq I | State A} := by
  let f (p : Sq I × (I → ℝ)) := rep p.1 p.2
  have e : {A : Sq I | State A} = f '' ({U : Sq I | Orth U} ×ˢ {a : I → ℝ | Simplex a}) := by
    ext A
    constructor
    · intro s
      obtain ⟨U,a,u,d,rfl⟩ := State.spectral s
      exact ⟨(U,a),⟨u,d⟩,rfl⟩
    · rintro ⟨⟨U,a⟩,h,rfl⟩
      exact Orth.state h.1 h.2
  rw [e]
  apply ((compact_orth I).prod (compact_simplex I)).image
  unfold f rep;fun_prop

theorem pos_prod (s : ∀ i, State (A i)) : 0 < ∏ i, F (A i) :=
  prod_pos fun j _ => (s j).F_pos

theorem maximize (s : ∀ i, State (A i)) : ∃ B : I → Sq I, Peak B ∧ objective A ≤ objective B := by
  let S := {M : I → Sq I | ∀ i, State (M i)}
  have hc : IsCompact S := isCompact_pi_infinite (s:=fun _ : I => {N : Sq I | State N})
    fun _ => compact_state I
  have cont : ContinuousOn objective S := by
    have hd : Continuous (fun M : I → Sq I => (disc M).re^2) := by unfold disc;fun_prop
    have he : ContinuousOn (fun M : I → Sq I => ∏ i, F (M i)) S := by
      apply continuousOn_finsetProd
      intro i _
      unfold F energy
      apply ContinuousOn.add
      · unfold rt;fun_prop
      apply ContinuousOn.div
      · unfold rt;fun_prop
      · unfold rt;fun_prop
      · intro M hM
        rw [(hM i).rt_eq]
        norm_num
    exact hd.continuousOn.div he fun _ hM => (pos_prod hM).ne'
  obtain ⟨B,hB,max⟩ := hc.exists_isMaxOn ⟨A,s⟩ cont
  exact ⟨B,⟨hB,fun _ h => max h⟩,max s⟩

theorem Peak.compare (p : Peak A) (i : I) {M : Sq I} (s : State M) :
    (slot A i M).re^2*F (A i) ≤ (disc A).re^2*F M := by
  have h (j : I) : State (update A i M j) := by
    by_cases e : j = i
    · simpa [e] using s
    · rw [update_of_ne e];exact p.state j
  have k := (div_le_div_iff₀ (pos_prod h) (pos_prod p.state)).mp (p.best _ h)
  have q : (∏ j ∈ univ.erase i, F (update A i M j)) = ∏ j ∈ univ.erase i, F (A j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase _ (fun j => F (A j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => F (update A i M j)) (mem_univ i),q,update_self,
    ← mul_assoc,← mul_assoc] at k
  exact le_of_mul_le_mul_right k (prod_pos fun j _ => (p.state j).F_pos)

theorem Peak.vary (p : Peak A) (i : I) {M : Sq I} (s : M.PosSemidef) :
    (slot A i M).re^2*F (A i) ≤ (disc A).re^2*F M := by
  by_cases e : M = 0
  · simp [e,F_zero]
  obtain ⟨r,B,hr,hB,rfl⟩ := normalize s e
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,F_scale B hr]
  linarith only [mul_le_mul_of_nonneg_left (p.compare i hB) (sq_nonneg r)]
end Bethe
