import BoardEleven

/-! A signed exclusion test on eleven vertices. For each coordinate of the row,
bound the contribution using a sign or a single incidence.
The numerical comparisons are on closed integers. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Order11.Board
noncomputable section
open scoped Classical

variable (b : Board)

def term (i j : ℕ) (z : ℤ) := if b.arc i j then z else 0

theorem off (i j : ℕ) (z : ℤ) (h : ¬b.arc i j) : b.term i j z ≤ 0 := by
  simp [term,h]

theorem on (i j : ℕ) (z : ℤ) (h : b.arc i j) : b.term i j z ≤ z := by
  simp [term,h]

theorem plus (i j : ℕ) (z : ℤ) (h : decide (0 ≤ z) = true) : b.term i j z ≤ z := by
  unfold term
  split
  · exact le_rfl
  exact of_decide_eq_true h

theorem minus (i j : ℕ) (z : ℤ) (h : decide (z ≤ 0) = true) : b.term i j z ≤ 0 := by
  unfold term
  split
  · exact of_decide_eq_true h
  exact le_rfl

theorem diagonal (i : ℕ) (z : ℤ) : b.term i i z ≤ 0 := b.off i i z (b.pack.oriented.loopless _)

def total (w : ℕ → ℤ) :=
  w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + w 10)))))))))

theorem total_eq (w : ℕ → ℤ) : ∑ j : Fin 11, w j.val = total w := by
  simp [Fin.sum_univ_succ,total]

def good (w : ℕ → ℤ) (i : ℕ) :=
  3 * total (fun j => b.term i j (w j)) + w i ≤ total w

theorem row (w : ℕ → ℤ) (i : ℕ) (a c d e f g h j k l n : ℤ)
    (calcOk : decide (3*(a+(c+(d+(e+(f+(g+(h+(j+(k+(l+n)))))))))) + w i ≤ total w) = true)
    (ha : b.term i 0 (w 0) ≤ a) (hc : b.term i 1 (w 1) ≤ c)
    (hd : b.term i 2 (w 2) ≤ d) (he : b.term i 3 (w 3) ≤ e)
    (hf : b.term i 4 (w 4) ≤ f) (hg : b.term i 5 (w 5) ≤ g)
    (hh : b.term i 6 (w 6) ≤ h) (hj : b.term i 7 (w 7) ≤ j)
    (hk : b.term i 8 (w 8) ≤ k) (hl : b.term i 9 (w 9) ≤ l)
    (hn : b.term i 10 (w 10) ≤ n) :
    b.good w i := by
  have le := add_le_add ha (add_le_add hc (add_le_add hd (add_le_add he
    (add_le_add hf (add_le_add hg (add_le_add hh (add_le_add hj (add_le_add hk (add_le_add hl hn)))))))))
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left le (by decide : (0:ℤ) ≤ 3)) _)
    (of_decide_eq_true calcOk)

/-- A positive coordinate can occur anywhere in the signed row. -/
theorem signed (w : ℕ → ℤ) (pos : ℕ) (lt : decide (pos < 11) = true)
    (hp : decide (0 < w pos) = true)
    (a : b.good w 0) (c : b.good w 1) (d : b.good w 2) (e : b.good w 3)
    (f : b.good w 4) (g : b.good w 5) (h : b.good w 6) (j : b.good w 7)
    (k : b.good w 8) (l : b.good w 9) (m : b.good w 10) : False := by
  let u := Equiv.ofBijective b.atFin b.bij
  let z (v : b.V) := w (u.symm v).val
  have zw (i : Fin 11) : z (u i) = w i.val := by simp [z]
  have tot : ∑ v, z v = total w := (Fintype.sum_equiv u _ z (fun i => (zw i).symm)).symm.trans
    (total_eq w)
  have non (v) : 0 ≤ evalRow b.r (fun i => -z i) v := by
    rw [neg_eval,formula,tot]
    obtain ⟨i,rfl⟩ := u.surjective v
    rw [zw]
    have inc : ∑ v ∈ firstNeighbors b.r (u i), z v =
        total (fun j => b.term i.val j (w j)) := by
      rw [← total_eq]
      have eq : firstNeighbors b.r (u i) = univ.filter (b.r (u i)) := by ext; simp
      rw [eq,sum_filter]
      symm
      apply Fintype.sum_equiv u
      intro t
      change b.term i.val t.val (w t.val) = if b.r (u i) (u t) then z (u t) else 0
      rw [zw]
      rfl
    rw [inc,neg_nonneg,sub_nonpos]
    have t : ∀ n : ℕ, n < 11 → b.good w n := by
      intro n bound
      have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact t i.val i.isLt
  have low := b.pack.reflects _ non (u ⟨pos,of_decide_eq_true lt⟩)
  rw [zw] at low
  exact (not_lt.mpr (neg_nonneg.mp low)) (of_decide_eq_true hp)

def weights (a c d e f g h j k l n : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => c
  | 2 => d
  | 3 => e
  | 4 => f
  | 5 => g
  | 6 => h
  | 7 => j
  | 8 => k
  | 9 => l
  | _ => n

end
end Triangle.Strict.Order11.Board
