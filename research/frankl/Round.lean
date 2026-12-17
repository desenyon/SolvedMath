import Dyadic
/-! Use the largest power of two below each weight, normalized by the
smallest such power in order to create a row without auxiliary bits. -/
open Finset
namespace Frankl
def down (n : ℕ) : ℤ := (2 : ℤ)^Nat.log 2 n

theorem down_bounds {n : ℕ} (h : 0 < n) : down n ≤ (n:ℤ) ∧ (n:ℤ) < 2 * down n := by
  have h₁ := Nat.pow_log_le_self 2 h.ne'
  have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rw [pow_succ] at h₂
  unfold down
  have e : ((2^Nat.log 2 n : ℕ):ℤ) = 2^Nat.log 2 n := by simp
  omega

theorem rounded {X V : Type} [Fintype X] [DecidableEq V] {r : X → Finset V} {w : X → ℕ}
    (hf : Conjecture) (t : Table r) (m : Rising r w) :
    ∃ y, 0 ≤ ∑ a, down (w a) * sign y (r a) := by
  obtain ⟨b,_,_⟩ := t.live
  let L a := Nat.log 2 (w a)
  obtain ⟨a,_,h⟩ := exists_min_image univ L ⟨b,mem_univ _⟩
  let k i := L i - L a
  have mono : Rising r k :=
    fun _ _ e => Nat.sub_le_sub_right (Nat.log_mono_right (m e)) _
  obtain ⟨y,d⟩ := dyadic hf t mono ⟨a,Nat.sub_self _⟩
  refine ⟨y,?_⟩
  have e (i) : down (w i) = (2:ℤ)^(L a)*2^(k i) := by
    rw [← pow_add,show L a + k i = L i from Nat.add_sub_of_le (h i (mem_univ _))]
    rfl
  simp only [e,mul_assoc,← mul_sum]
  exact mul_nonneg (pow_nonneg (by decide) _) d
end Frankl
