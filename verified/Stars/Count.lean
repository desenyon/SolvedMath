import Stars.Graph
/-! The counting problem. For a partial edge set the uniform average
ignores the unused edge signs. On the full graph we count actual functions. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

def valid (s : Finset E) (x : E → Bool) : Prop :=
  ∀ i ∈ (univ : Finset V), good (G.inc s i) x
instance (s : Finset E) (x : E → Bool) : Decidable (G.valid s x) := by unfold valid; infer_instance
def ind (s : Finset E) (x : E → Bool) : ℝ := if G.valid s x then 1 else 0
def mass (s : Finset E) : ℝ := 2 ^ s.card * av (G.ind s)
def count : ℕ := (univ.filter (G.valid univ)).card

omit [Fintype E] [DecidableEq E] in
lemma ind_eq (s : Finset E) (x : E → Bool) :
    G.ind s x = ∏ i, if good (G.inc s i) x then (1:ℝ) else 0 := by
  simp only [ind,valid,prod_boole]
  split <;> simp_all

lemma mass_univ : G.mass univ = G.count := by
  unfold mass av ind count
  rw [sum_boole,card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_comm,div_mul_cancel₀ _ (by positivity)]

lemma mass_nn (s : Finset E) : 0 ≤ G.mass s :=
  mul_nonneg (by positivity) (av_nn fun _ => by unfold ind; split <;> norm_num)
end Stars.Host
