module
public import M.Lines

@[expose] public section
noncomputable section
namespace Bases
open Real Finset Modulus
variable {D I : Type} [Fintype D]

def Good (p : ℕ) := 8 ≤ p ∧ level^(p-8) ≤ tiny

theorem eventually_good : ∃ N, ∀ p ≥ N, Good p := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [level] : 0 ≤ level)
    (by norm_num [level] : level < 1)
  obtain ⟨n,h⟩ := Filter.eventually_atTop.1 (t.eventually (gt_mem_nhds tiny_pos))
  exact ⟨n+8,fun p hp => ⟨by omega,(h (p-8) (by omega)).le⟩⟩

def multi (a : Bool) : ℝ := if a then 2 else 1
def bump (a : Bool) : ℝ := if a then 512 else 1
def wgt (p : ℕ) (a b : Bool) (x : ℝ) :=
  if a || b then bump a * bump b * tiny * x^8 else x^p

def weak (a b : Bool) (x : ℝ) := a = true ∨ b = true ∨ x ≤ level

theorem multi_bounds (a : Bool) : 1 ≤ multi a ∧ multi a ≤ 2 := by
  cases a <;> norm_num [multi]

theorem wgt_comm (p : ℕ) (a b : Bool) (x : ℝ) : wgt p a b x = wgt p b a x := by
  rw [wgt,wgt,Bool.or_comm a b,mul_comm (bump a)]

variable {p : ℕ} {a b : Bool} {x : ℝ}
theorem wgt_nonneg (p : ℕ) (a b : Bool) (hx : 0 ≤ x) : 0 ≤ wgt p a b x := by
  have := tiny_pos
  have h (c : Bool) : 0 < bump c := by cases c <;> norm_num [bump]
  have := h a
  have := h b
  unfold wgt
  split <;> positivity

theorem weak_est (hp : Good p) (hx : 0 ≤ x) (h : weak a b x) :
    wgt p a b x ≤ bump a * bump b * tiny * x^8 := by
  rw [wgt]
  split
  · exact le_rfl
  next h' =>
    have hx' : x ≤ level := by cases a <;> cases b <;> simp_all [weak]
    have he : bump a * bump b = 1 := by cases a <;> cases b <;> simp_all [bump]
    rw [he,one_mul]
    calc
      x^p = x^(p-8)*x^8 := by rw [←pow_add,Nat.sub_add_cancel hp.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hx hx' _).trans hp.2) (by positivity)

theorem bump_bound (a b : Bool) : bump a * bump b * tiny ≤ edge := by
  have := cutoff_pos
  cases a <;> cases b <;> norm_num [bump,tiny,edge] <;> field_simp <;> norm_num

theorem weak_est' (hp : Good p) (hx : 0 ≤ x) (h : weak a b x) :
    wgt p a b x ≤ edge * x^8 :=
  (weak_est hp hx h).trans (mul_le_mul_of_nonneg_right (bump_bound _ _) (by positivity))

theorem wgt_cap (hp : Good p) (a b : Bool) (hx : 0 ≤ x) (h : x ≤ 1) :
    wgt p a b x ≤ x^4 := by
  rw [wgt]
  split
  · exact (mul_le_of_le_one_left (by positivity) ((bump_bound a b).trans
      (edge_le.trans (by norm_num)))).trans
        (pow_le_pow_of_le_one hx h (by norm_num))
  · exact pow_le_pow_of_le_one hx h (by have := hp.1; omega)

variable [Fintype I] [DecidableEq I]

def load (V : I → D → ℂ) (i : I) : ℝ :=
  ∑ j ∈ univ.erase i, overlap (V i) (V j) ^ 4
def mass (p : ℕ) (V : I → D → ℂ) (b : I → Bool) (i : I) : ℝ :=
  ∑ j ∈ univ.erase i, wgt p (b i) (b j) (overlap (V i) (V j))
def price (p : ℕ) (V : I → D → ℂ) (b : I → Bool) (i : I) : ℝ :=
  multi (b i) * log (1+mass p V b i)
def score (p : ℕ) (V : I → D → ℂ) (b : I → Bool) : ℝ := ∑ i, price p V b i

theorem load_nn (V : I → D → ℂ) (i : I) : 0 ≤ load V i :=
  sum_nonneg fun j _ => by positivity
theorem mass_nn (p : ℕ) (V : I → D → ℂ) (b : I → Bool) (i : I) : 0 ≤ mass p V b i :=
  sum_nonneg fun _ _ => wgt_nonneg _ _ _ (nn _ _)

variable {V : I → D → ℂ} {b : I → Bool}

theorem mass_le (hp : Good p) (hV : ∀ i, normalized (V i)) (b : I → Bool) (i : I) :
    mass p V b i ≤ load V i :=
  sum_le_sum fun j _ => wgt_cap hp _ _ (nn _ _) (cap (hV i) (hV j))

theorem price_bound (hp : Good p) (hV : ∀ i, normalized (V i)) {i : I} (hi : b i = false) :
    price p V b i ≤ log (1+2*load V i) := by
  rw [price,hi,show multi false = 1 from rfl,one_mul]
  exact log_le_log (by have := mass_nn p V b i; positivity) (by linarith [mass_le hp hV b i,load_nn V i])

theorem weak_bound (hp : Good p) (hV : ∀ i, normalized (V i)) {i : I}
    (h : ∀ j, i ≠ j → weak (b i) (b j) (overlap (V i) (V j)))
    {r : ℝ} (hr : 0 < r) (hs : load V i ≤ 2*r) :
    price p V b i ≤ lower r := by
  have ht := mass_nn p V b i
  have e : mass p V b i ≤ edge * ∑ j ∈ univ.erase i, overlap (V i) (V j)^8 := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => weak_est' hp (nn _ _) (h j (ne_of_mem_erase hj).symm)
  refine le_trans (mul_le_mul_of_nonneg_right (multi_bounds _).2
    (log_nonneg (by linarith : 1 ≤ 1+mass p V b i))) (weak_cost hr (load_nn _ _) hs ht ?_ ?_)
  · refine e.trans ?_
    rw [mul_assoc]
    have a : (∑ j ∈ univ.erase i, overlap (V i) (V j)^8) ≤ load V i :=
      sum_le_sum fun j _ => pow_le_pow_of_le_one (nn _ _) (cap (hV i) (hV j)) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left a edge_pos.le,edge_pos,load_nn V i]
  · have a : (∑ j ∈ univ.erase i, overlap (V i) (V j)^8) ≤ (load V i)^2 := by
      rw [sq,load,sum_mul]
      apply sum_le_sum
      intro j hj
      rw [show overlap (V i) (V j)^8 = overlap (V i) (V j)^4 * overlap (V i) (V j)^4 by ring]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun k => overlap (V i) (V k)^4)
        (fun _ _ => by positivity) hj) (by positivity)
    exact e.trans ((mul_le_mul_of_nonneg_left a edge_pos.le).trans
      (by have := edge_pos; nlinarith [mul_nonneg edge_pos.le (sq_nonneg (load V i))]))

end Bases
