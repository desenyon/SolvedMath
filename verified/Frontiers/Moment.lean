import Frontiers.Transfer
noncomputable section
namespace Four
open Stars Finset
variable {V : Type} [Fintype V] [DecidableEq V]

lemma marginal (i : V) (f : ℝ → ℝ) :
    (av fun x : V → Label => f (spin (x i))) = (8*f 0 + f 1 + f (-1))/10 := by
  have a := label_av (fun j b => if j=i then f (spin b) else 1)
  have e (j : V) : (av fun b => if j=i then f (spin b) else 1) =
      if j=i then av (fun b => f (spin b)) else 1 := by by_cases h : j=i <;>simp [h]
  simp only [e,Fintype.prod_ite_eq',spin_av] at a
  exact a

def side (s : Finset V) (x : V → Label) (w : ℝ) := ∏ j ∈ s, (1 + spin (x j)*w)
def evalSpin (d : ℕ) (z u v : ℝ) := (8 + bias d z 1*u + bias d z (-1)*v)/10

omit [Fintype V] [DecidableEq V] in
lemma eval_L (s : Finset V) (i : V) (x : V → Label) :
    L s i x = evalSpin s.card (spin (x i)) (side s x 1) (side s x (-1)) := by
  unfold L Y K
  rw [spin_av (fun t => bias s.card (spin (x i)) t * ∏ j ∈ s, (1 + spin (x j) * t))]
  simp [bias,evalSpin,side]

omit [Fintype V] [DecidableEq V] in
lemma L_pos (s : Finset V) (i : V) (x : V → Label) : 0 < L s i x := by
  have q (w : ℝ) (h : w = 1 ∨ w = -1) : 0 ≤ side s x w := by
    apply prod_nonneg;intro j _
    rcases h with rfl|rfl <;> unfold spin <;> split_ifs <;> norm_num
  have b (w : ℝ) (h : w = 1 ∨ w = -1) : 0 ≤ bias s.card (spin (x i)) w := by
    rcases h with rfl|rfl <;> unfold bias spin <;> split_ifs <;> norm_num
  rw [eval_L,evalSpin]
  have u : 0 ≤ bias s.card (spin (x i)) 1 * side s x 1 :=
    mul_nonneg (b _ (.inl rfl)) (q _ (.inl rfl))
  have v : 0 ≤ bias s.card (spin (x i)) (-1) * side s x (-1) :=
    mul_nonneg (b _ (.inr rfl)) (q _ (.inr rfl))
  exact div_pos (by linarith) (by norm_num)

def trial (d : ℕ) (i : V) (s : Finset V) (u v : ℕ) (x : V → Label) :=
  evalSpin d (spin (x i)) (u * side s x 1) (v * side s x (-1)) ^ 5

lemma iterate (d : ℕ) (i : V) (s : Finset V) (hi : i ∉ s) (u v : ℕ) :
    av (trial d i s u v) = (mom (d == 4) s.card u v : ℝ)/(10^(s.card+1)*20^5) := by
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    have e (x : V → Label) : trial d i ∅ u v x = evalSpin d (spin (x i)) u v ^5 := by
      simp [trial,side]
    simp_rw [show trial d i ∅ u v = _ from funext e]
    rw [marginal i (fun z => evalSpin d z u v ^5),card_empty,mom]
    by_cases h : d = 4 <;> simp [evalSpin,bias,h] <;> ring
  | @insert j s hj ih =>
    have n := ne_of_mem_of_not_mem (mem_insert_self j s) hi
    have p : i ∉ s := fun h => hi (mem_insert_of_mem h)
    have e (x y : V → Label) (w : ℝ) :
        side (insert j s) (Four.mix {j} x y) w = (1 + spin (y j)*w)*side s x w := by
      unfold side;rw [prod_insert hj]
      have r : Four.mix {j} x y j = y j := by simp [Four.mix]
      rw [r];congr 1
      apply prod_congr rfl;intro k hk
      have a : k ≠ j := by rintro rfl;contradiction
      simp [Four.mix,a]
    have r (x : V → Label) :
        (av fun y => trial d i (insert j s) u v (Four.mix {j} x y)) =
        (8*trial d i s u v x + trial d i s (2*u) 0 x + trial d i s 0 (2*v) x)/10 := by
      let f (t : ℝ) := evalSpin d (spin (x i)) (u*((1+t*1)*side s x 1))
        (v*((1+t*(-1))*side s x (-1))) ^5
      have q (y : V → Label) : trial d i (insert j s) u v (Four.mix {j} x y) = f (spin (y j)) := by
        unfold trial f;rw [e,e];simp [Four.mix,n.symm]
      simp_rw [q,marginal]
      have a : f 0 = trial d i s u v x := by simp [f,trial]
      have b : f 1 = trial d i s (2*u) 0 x := by
        unfold f trial;push_cast;congr 2 <;> ring
      have c : f (-1) = trial d i s 0 (2*v) x := by
        unfold f trial;push_cast;congr 2 <;> ring
      rw [a,b,c]
    rw [← replaceAvg {j}]
    simp_rw [r,div_eq_mul_inv,av_rmul,av_add,av_mul,ih p]
    rw [card_insert_of_not_mem hj,mom]
    push_cast
    rw [pow_succ (10:ℝ) (s.card+1)]
    ring

theorem fifth_moment (s : Finset V) (i : V) (hi : i ∉ s) :
    (av fun x => L s i x ^5) =
      (mom (s.card == 4) s.card 1 1 : ℝ)/(10^(s.card+1)*20^5) := by
  rw [← iterate _ i s hi]
  apply Stars.cong;intro x;simp [trial,eval_L]
end Four
