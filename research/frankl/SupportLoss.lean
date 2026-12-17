import Unpaid

/-! If the full trace occurs twice then negative mean on the extra
copies needs at least two distinct negative terms. -/
open Finset
namespace Frankl.Twins
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {q : V → ℝ} {k : Views r x}

def load (q : V → ℝ) (i : Views r x) : ℝ := ∑ y ∈ i.val, q y

theorem load_nonneg (c : Common (P r x) q) (i : Views r x) : 0 ≤ load q i :=
  sum_nonneg fun _ _ => c.pos _

theorem load_value (c : Common (P r x) q) (i : Views r x) :
    value (P r x) q i = 2 * load q i - 1 := by
  change tiltScore (ground (P r x)) q i.val = _
  rw [tilt_formula _ _ _ c.norm,ground_eq,inter_eq_right.mpr (view_sub i)]
  rfl

theorem load_top (f : Full r x k) (c : Common (P r x) q) : load q k = 1 := by
  rw [load,f.2,← ground_eq]
  exact c.norm

theorem load_union (c : Common (P r x) q) {i j : Views r x}
    (h : i.val ∪ j.val = kept r x) : 1 ≤ load q i + load q j := by
  have n := c.norm
  rw [ground_eq] at n
  rw [load,load,← sum_union_inter,h,n]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => c.pos _)

theorem expand (r : X → Finset V) (w : X → ℝ) (q : V → ℝ) :
    mean (ground r) q (score r w) = ∑ i, w i * value r q i := by
  unfold mean score
  simp only [mul_sum]
  rw [sum_comm]
  simp only [value,mul_sum,mul_left_comm (q _) (w _)]

theorem two_neg {Y : Type} [Fintype Y] [DecidableEq Y] (g : Y → ℝ) (j : Y)
    (h : ∑ i, g i < 0) (a : 0 ≤ g j) (b : ∀ i, -g j ≤ g i) :
    ∃ i l, i ≠ l ∧ g i < 0 ∧ g l < 0 := by
  obtain ⟨i,hi⟩ : ∃ i, g i < 0 := by
    by_contra! no
    exact h.not_ge (sum_nonneg fun k _ => no k)
  have n : i ≠ j := by intro s;rw [s] at hi;exact hi.not_ge a
  by_contra! no
  have l : 0 ≤ ∑ k ∈ ({i,j} : Finset Y), g k := by rw [sum_pair n];linarith only [b i]
  apply h.not_ge
  refine l.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  intro k _ nk
  exact no i k (fun e => nk (by simp [← e])) hi

def Light (r : X → Finset V) (w : X → ℝ) (x : V) (q : V → ℝ) (i : Views r x) :=
  Twin r x i ∧ 0 < cheap r w x i ∧ 2 * load q i < 1

theorem two_light (b : Rows r w) (f : Full r x k) (c : Common (P r x) q)
    (u : mean (ground (P r x)) q (score (P r x) (cheap r w x)) < 0) :
    ∃ i j, i ≠ j ∧ Light r w x q i ∧ Light r w x q j := by
  let g (i : Views r x) := cheap r w x i * value (P r x) q i
  rw [expand] at u
  have top : g k = cheap r w x k := by
    unfold g
    rw [load_value c,load_top f c]
    ring
  have a : 0 ≤ g k := top.symm ▸ cheap_pos b.mass k
  have l (i) : -g k ≤ g i := by
    unfold g
    rw [load_value c,load_value c,load_top f c]
    linarith only [f.ceiling b i,mul_nonneg (cheap_pos b.mass i) (load_nonneg c i)]
  have z (i) (e : g i < 0) : Light r w x q i := by
    unfold g at e
    rw [load_value c] at e
    have m := cheap_pos b.mass i
    have p : 0 < cheap r w x i := m.lt_of_ne fun a => by rw [← a,zero_mul] at e;exact lt_irrefl _ e
    refine ⟨by_contra fun n => p.ne' (cheap_zero b.mass n),p,?_⟩
    exact lt_of_not_ge fun v => e.not_ge (mul_nonneg m (sub_nonneg.mpr v))
  obtain ⟨i,j,ne,p,d⟩ := two_neg g k u a l
  exact ⟨i,j,ne,z i p,z j d⟩
end
end Frankl.Twins
