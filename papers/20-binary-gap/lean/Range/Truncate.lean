module
public import Range.Weights
@[expose] public section
namespace BinaryRange
open Finset

def term (i m h : ℕ) : ℤ := (-1)^i * (m-i).choose i * fac (h-i)
def truncation (d m h : ℕ) := ∑ i ∈ range (d+1), term i m h

theorem term_step (i m h : ℕ) :
    term (i+1) (m+2) h = term (i+1) (m+1) h - term i m (h-1) := by
  unfold term
  by_cases hi : i ≤ m
  · rw [show m+2-(i+1)=(m-i)+1 by omega,show m+1-(i+1)=m-i by omega,
      Nat.choose_succ_succ,show h-1-i=h-(i+1) by omega,pow_succ]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m+2-(i+1) < i+1),
      Nat.choose_eq_zero_of_lt (by omega : m+1-(i+1) < i+1),
      Nat.choose_eq_zero_of_lt (by omega : m-i < i)]
    simp

theorem tr_step (d m h : ℕ) :
    truncation (d+1) (m+2) h = truncation (d+1) (m+1) h - truncation d m (h-1) := by
  unfold truncation
  rw [sum_range_succ',sum_range_succ' (fun i => term i (m+1) h)]
  simp only [term_step,sum_sub_distrib]
  have e : term 0 (m+2) h = term 0 (m+1) h := by simp [term]
  rw [e]; ring

theorem small_tr (d m h : ℕ) (hm : m ≤ 1) : truncation d m h = fac h := by
  rw [truncation,sum_range_succ']
  have he (i : ℕ) : term (i+1) m h=0 := by
    rw [term,Nat.choose_eq_zero_of_lt (by omega : m-(i+1) < i+1)]
    simp
  simp [he,show term 0 m h=fac h by simp [term]]

theorem tr_bounds (N : ℕ)
    (H : ∀ q < N, ∀ m ≤ 2*q, 0 ≤ rook m fac q)
    (m h d : ℕ) (hn : h ≤ N) (hm : m ≤ 2*h) :
    (d%2=0 → rook m fac h ≤ truncation d m h) ∧
    (d%2=1 → truncation d m h ≤ rook m fac h) := by
  induction m using Nat.strong_induction_on generalizing h d with
  | h m ih =>
    match m with
    | 0 => simp [small_tr d 0 h (by omega),rook]
    | 1 => simp [small_tr d 1 h (by omega),rook]
    | a+2 =>
      have e := ih (a+1) (by omega) h d hn (by omega)
      rw [rook]
      cases d with
      | zero =>
        have hs := H (h-1) (by omega) a (by omega)
        have hh := e.1 rfl
        simp [truncation,term] at hh ⊢
        linarith
      | succ d =>
        have he := ih a (by omega) (h-1) d (by omega) (by omega)
        rw [tr_step]
        constructor <;> intro hd
        · exact sub_le_sub (e.1 hd) (he.2 (by omega))
        · exact sub_le_sub (e.2 hd) (he.1 (by omega))

end BinaryRange
