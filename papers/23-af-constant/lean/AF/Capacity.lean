module
public import AF.Entropy

@[expose] public section
noncomputable section
namespace AF
open Finset Real Sum Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {V : Sq I} {W : I → Sq I} {a : I → I → ℝ} {x : Key I → ℝ}

theorem det_herm (hv : Orth V) (b : I → ℝ) :
    (herm V b).det = ↑(∏ i, b i) := by
  rw [← det_rot hv,herm_diag hv,det_diagonal,Complex.ofReal_prod]

theorem slot_log (ha : ∀ i j, 0 < a i j) (hs : ∑ i, herm (W i) (a i) = 1)
    (hx : ∀ p, 0 < x p) (hv : Orth V) {b : I → ℝ} (hb : ∀ l, 0 < b l)
    (he : pencilAt W a (fun p => x p) = herm V b) (l : I) :
    ∑ i, ∑ j, overlap V (W i) l j * a i j * log (x (inl (i,j))) ≤ log (b l) := by
  let w (p : I × I) := overlap V (W p.1) l p.2 * a p.1 p.2
  have hw : ∀ p, 0 ≤ w p := fun p => mul_nonneg (Complex.normSq_nonneg _) (ha _ _).le
  have ht : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]
    unfold w
    simp_rw [← ev_expand,← ev_sum,hs]
    simp [ev,show Vᴴ * V = 1 from hv]
  have hg : ∑ p, w p * x (inl p) = b l := by
    rw [← ev_own hv b l,← he,pencil_sum,ev_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ev_expand]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  have hh := log_average hw ht (fun p => hx (inl p)) (hb l) hg
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem det_bound [Nonempty I] (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j)
    (hs : ∑ i, herm (W i) (a i) = 1) (hx : ∀ p, 0 < x p) :
    ∃ d : ℝ, (pencilAt W a (fun p => x p)).det = d ∧
      exp (∑ i, ∑ j, a i j * log (x (inl (i,j)))) ≤ d := by
  obtain ⟨V,b,hv,hb,he⟩ := spectral_pos (pencil_pos hW ha hx)
  refine ⟨∏ l, b l,by rw [he,det_herm hv],?_⟩
  apply (le_log_iff_exp_le (prod_pos fun l _ => hb l)).mp
  rw [log_prod (fun l _ => (hb l).ne')]
  apply le_trans _ (sum_le_sum (fun l _ => slot_log ha hs hx hv hb he l))
  rw [sum_comm (f:=fun l i => ∑ j, overlap V (W i) l j * a i j * log (x (inl (i,j))))]
  apply sum_le_sum
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j _
  simp_rw [← Finset.sum_mul,overlap_comm V (W i),overlap_sum (hW i) hv,one_mul]
  exact le_rfl

def weights (a : I → I → ℝ) (p : I × I) := a p.1 p.2
def entropy (a : I → I → ℝ) := -(∑ i, ∑ j, a i j * log (a i j))

theorem initial_capacity [Nonempty I] (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j)
    (hs : ∑ i, herm (W i) (a i) = 1) (ht : ∀ i, ∑ j, a i j = 1) :
    capacity (weights a) univ (entropy a) (targetPoly W a) := by
  intro x hx
  obtain ⟨d,hd,hp⟩ := det_bound hW ha hs hx
  rw [targetPoly,hd,mate_value hx,← Complex.ofReal_mul,Complex.ofReal_re]
  apply le_trans _ (mul_le_mul hp (mate_bound ha ht hx) (exp_pos _).le
    ((exp_pos _).le.trans hp))
  rw [← exp_add,exp_le_exp,entropy,Fintype.sum_prod_type]
  simp only [bill,weights,sum_add_distrib,sum_sub_distrib]
  exact le_of_eq (by ring)
