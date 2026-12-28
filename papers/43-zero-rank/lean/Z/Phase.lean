module
public import Z.Rotation

@[expose] public section
noncomputable section
namespace Vanish
open Equiv Finset
variable {m k : ℕ}

def rowSign (s : Fin m) : Idx m k → ℚ
  | .inl i => if i.val < s.val+1 then -1 else 1
  | .inr _ => 1

def colSign (s : Fin m) : Idx m k → ℚ
  | .inr (.inr (.inl j)) => if j.val < s.val then -1 else 1
  | _ => 1

def reduced (s : Fin m) (b : ℕ) :=
  if b < s.val+1 then 2*m-(s.val+1)+b else b-(s.val+1)

theorem change_phase (s i : Fin m) (b : ℕ) (hb : b<2*m) :
    phase (rot s i) (reduced s b) =
      (if i.val<s.val+1 then -1 else 1) * phase i b := by
  simp only [phase,rot,reduced]
  split_ifs <;> first | omega | norm_num

theorem single_phase (s i : Fin m) (j : Singles m) (hj : j.val≠s.val) :
    phase (rot s i) ((singletonTurn s j).val+1) =
    (if j.val<s.val then -1 else 1) * phase (rot s i) (reduced s (j.val+1)) := by
  generalize rot s i = r
  unfold Singles at *
  simp only [phase,singletonTurn,reduced]
  split_ifs <;> first | omega | norm_num

theorem prefix_product (n r : ℕ) (h : r ≤ n) :
    (∏ i : Fin n, if i.val < r then (-1:ℚ) else 1) = (-1)^r := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < r then (-1:ℚ) else 1),
    ← prod_filter]
  have e : (range n).filter (· < r) = range r := by ext; simp; omega
  rw [e,prod_const,card_range]

theorem overall (s : Fin m) (k : ℕ) :
    (∏ i : Idx m k, rowSign s i) * (∏ i : Idx m k, colSign s i) = -1 := by
  have h1 := prefix_product m (s.val+1) (by omega)
  have h2 := prefix_product (m-1) s.val (by omega)
  simp only [Idx,Low,Tail,Singles,Fintype.prod_sum_type,rowSign,colSign,prod_const_one,mul_one,
    one_mul,h1,h2]
  rw [pow_succ, mul_right_comm, ← mul_pow]
  norm_num

variable [NeZero m]
theorem nonsingle_phase (s i : Fin m) (j : Idx m k) (hj : ∀ u : Singles m,
    j = .inr (.inr (.inl u)) → u.val ≠ s.val) :
    phase (rot s i) (column (turnCol s k j)) =
    colSign s j * ((if i.val<s.val+1 then -1 else 1)*phase i (column j)) := by
  change phase (rot s i) (column (move s j)) = _
  have hb : column j < 2*m := by
    rcases j with j|j|j|j <;> simp only [column] <;> unfold Singles at * <;> omega
  rw [← change_phase s i _ hb]
  rcases j with j|j|j|j
  · simp only [move,colSign,one_mul]
    congr 1
    by_cases h : j.val < s.val+1 <;> simp [column,reduced,rot,h]; omega
  · simp only [move,colSign,one_mul]
    congr 1
    have hn : ¬ j.val+m < s.val+1 := by omega
    by_cases h : j.val < s.val+1 <;> simp [column,reduced,rot,h,hn] <;> omega
  · exact single_phase s i j (hj j rfl)
  · change phase (rot s i) (j.2-bigShift s).val =
      1 * phase (rot s i) (reduced s j.2.val)
    rw [one_mul]
    congr 1
    by_cases h : j.2 < bigShift s
    · rw [wrap h]
      exact (ite_eq_left h).symm
    · rw [Fin.sub_val_of_le (le_of_not_gt h)]
      exact (ite_eq_right h).symm
