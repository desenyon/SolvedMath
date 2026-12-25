module
public import Range.Fifth
@[expose] public section
namespace BinaryRange

theorem bounds (h : ℕ) : ∀ m ≤ 2*h, 0 ≤ rook m fac h ∧
    rook m fac h ≤ fac h ∧ (3 ≤ h → fac h ≤ 32 * rook m fac h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have H : ∀ q < h, ∀ m ≤ 2*q, 0 ≤ rook m fac q :=
      fun q hq m hm => (ih q hq m hm).1
    have mono : ∀ m < 2*h, rook (m+1) fac h ≤ rook m fac h := by
      intro m hm
      cases m with
      | zero => simp [rook]
      | succ a =>
        rw [rook]
        exact sub_le_self _ (H (h-1) (by omega) a (by omega))
    have comp (i j : ℕ) (hi : i≤j) (hj : j≤2*h) : rook j fac h ≤ rook i fac h := by
      induction j,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj' h' => exact (mono j hj).trans (h' (by omega))
    have he : 0 ≤ rook (2*h) fac h ∧ (3 ≤ h → fac h ≤ 32*rook (2*h) fac h) := by
      match h with
      | 0 | 1 | 2 | 3 | 4 => decide
      | x+5 =>
        have e := (tr_bounds (x+5) H (2*(x+5)) (x+5) 5 le_rfl le_rfl).2 rfl
        have := fifth x
        have := fac_pos (x+5)
        omega
    intro m hm
    have hlo := comp m (2*h) hm le_rfl
    have hhi := comp 0 m (Nat.zero_le _) hm
    rw [rook] at hhi
    exact ⟨he.1.trans hlo,hhi,fun hh => (he.2 hh).trans (by omega)⟩

def E (h j : ℕ) := both (2*j) (2*(h-j)) fac h
def W (h j : ℕ) := weight h h j

theorem E_zero (h : ℕ) (hh : h≥3) : 0 < E h 0 ∧ E h 0 ≤ fac h ∧ fac h ≤ 32*E h 0 := by
  have he : E h 0 = rook (2*h) fac h := by simp [E,both,rook]
  rw [he]
  obtain ⟨_,ha,hb⟩ := bounds h (2*h) le_rfl
  have := fac_pos h
  exact ⟨by omega,ha,hb (by omega)⟩

theorem W_bounds (h j : ℕ) (hh : h%2=0) (hj : 2*j+2≤h) :
    0 < W h j ∧ W h j ≤ fac (h-(2*j+1)) ∧ fac (h-(2*j+1)) ≤ 32*W h j := by
  unfold W weight
  by_cases ht : 2*j+2=h
  · rw [show 2*h-4*j-3=1 by omega,show h-(2*j+1)=1 by omega,rook]; decide
  obtain ⟨_,ha,hb⟩ := bounds (h-(2*j+1)) (2*h-4*j-3) (by omega)
  have := fac_pos (h-(2*j+1))
  exact ⟨by omega,ha,hb (by omega)⟩

theorem W_last (h j : ℕ) (hj : 2*j+2=h) : W h j = 1 := by
  rw [W, weight,show 2*h-4*j-3=1 by omega,show h-(2*j+1)=1 by omega,rook]
  rfl

theorem E_step (h j : ℕ) (hj : 2*j+2≤h) : E h (j+1) = E h j + W h j := by
  have := adjacent h h j hj
  unfold E W
  omega

end BinaryRange
