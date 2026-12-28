module
public import D.Board
public import D.Walk

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : M I J} {S : Finset I} {T : Finset J} {i : I} {j : J}

theorem edge_slice (hi : i ∈ S) (hj : j ∈ T) (A : M I J) (l : ℕ) :
    (∑ R ∈ pool A S T (l+1), if (i,j) ∈ R then (1:F) else 0) =
      A i j * parity A (S.erase i) (T.erase j) l := by
  rcases two (A i j) with e | e
  · simp only [e,zero_mul]
    apply sum_eq_zero
    intro R h
    exact ite_eq_right fun hR => zero_ne_one (e.symm.trans ((in_pool.mp h).1.allow _ hR).2.2)
  rw [e,_root_.one_mul,sum_boole,parity]
  congr 1
  apply card_nbij' (fun R => R.erase (i,j)) (fun R => insert (i,j) R)
  · intro R h
    obtain ⟨m,t⟩ := mem_filter.mp h
    obtain ⟨g,r⟩ := in_pool.mp m
    exact in_pool.mpr ⟨g.remove _ t,by rw [card_erase_of_mem t,r]; omega⟩
  · intro R h
    obtain ⟨g,r⟩ := in_pool.mp h
    exact mem_filter.mpr ⟨in_pool.mpr ⟨g.add hi hj e,by rw [card_insert_of_notMem g.no,r]⟩,
      mem_insert_self _ _⟩
  · exact fun R h => insert_erase (mem_filter.mp h).2
  · exact fun R h => erase_insert (in_pool.mp h).1.no

theorem erase_recur (hi : i ∈ S) (T : Finset J) (A : M I J) (l : ℕ) :
    parity A S T (l+1) = parity A (S.erase i) T (l+1) +
      ∑ j ∈ T, A i j * parity A (S.erase i) (T.erase j) l := by
  have eq : pool A (S.erase i) T (l+1) =
      (pool A S T (l+1)).filter (fun R => ∀ p ∈ R, p.1 ≠ i) := by
    ext R
    simp only [mem_filter,in_pool]
    constructor
    · rintro ⟨h,k⟩
      have g := h.restrict (erase_subset _ _) (Subset.refl _)
      exact ⟨⟨g,k⟩,g.avoid.mp h⟩
    exact fun ⟨⟨g,k⟩,e⟩ => ⟨g.avoid.mpr e,k⟩
  rw [sum_congr rfl (fun j hj => (edge_slice hi hj A l).symm),sum_comm,
    parity,parity,eq,← sum_boole]
  let P := pool A S T (l+1)
  change (#P : F) = _
  rw [show (#P : F) = ∑ _ ∈ P, (1:F) by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro R h
  have g := (in_pool.mp h).1
  by_cases a : ∀ p ∈ R, p.1 ≠ i
  · rw [ite_eq_left a,sum_eq_zero (fun j _ => ite_eq_right (fun t => a (i,j) t rfl)),_root_.add_zero]
  rw [ite_eq_right a,_root_.zero_add]
  push Not at a
  obtain ⟨⟨r,j⟩,m,rfl⟩ := a
  rw [sum_eq_single_of_mem j (g.allow _ m).2.1]
  · simp [m]
  intro b _ e
  exact ite_eq_right fun t => e (congrArg Prod.snd (g.row (r,b) t (r,j) m rfl))

omit [DecidableEq I] in
theorem pair_cancel (A : M I J) (S : Finset I) (T : Finset J) (i : I) (l : ℕ) :
    (∑ j ∈ T, ∑ b ∈ T.erase j,
      A i j * (A i b * parity A S ((T.erase j).erase b) l)) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2,x.1⟩) ?_ ?_ ?_ ?_
  · intro x _
    change A i x.1 * (A i x.2 * _) + A i x.2 * (A i x.1 * _) = 0
    rw [erase_right_comm, _root_.mul_left_comm (A i x.1) (A i x.2),twice]
  · intro x hx _ e
    exact (mem_erase.mp (mem_sigma.mp hx).2).1 (congrArg Sigma.fst e)
  · intro x hx
    obtain ⟨a,b⟩ := mem_sigma.mp hx
    simp only [mem_sigma,mem_erase] at *; tauto
  intro x _; rfl

def omitV (A : M I J) (l : ℕ) : V I := fun i => parity A (univ.erase i) univ l

theorem omit_step (A : M I J) (l : ℕ) :
    omitV A (l+1) = parity A univ univ (l+1) • (1 : V I) + A *ᵥ omitV Aᵀ l := by
  funext i
  have e := erase_recur (mem_univ i) univ A l
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,_root_.mul_one,
    omitV,mulVec,dotProduct,e]
  have aux : (∑ j, A i j * parity Aᵀ (univ.erase j) univ l) =
      ∑ j, A i j * parity A (univ.erase i) (univ.erase j) l := by
    simp_rw [parity_swap Aᵀ,transpose_transpose]
    cases l with
    | zero => simp only [parity_zero]
    | succ l =>
      simp_rw [erase_recur (mem_univ i) _ A l,_root_.mul_add,Finset.mul_sum]
      rw [sum_add_distrib,pair_cancel,_root_.add_zero]
  rw [aux,_root_.add_assoc,twice,_root_.add_zero]
