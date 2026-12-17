import SmallLaws

/-! No fixed positive share assigned to the avoiding family ensures
half in the original family for an arbitrarily prescribed pivot.
The loss occurs for the uniform test even after optimizing both laws. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ} {p q : U d n → ℝ} {t : ℝ}

def gap (d n : ℕ) (y : U d n) : ℝ := column (F d n) y

theorem at_red (c : Law (rows (B d n)) q) :
    mean (ground (rows (B d n))) q (gap d n) = redValue d n := by
  refine Eq.trans (b := ∑ y ∈ ground (rows (B d n)), q y * redValue d n) ?_ ?_
  · apply sum_congr rfl
    rintro ⟨i,y⟩ h
    rw [b_ground,mem_red] at h
    subst y
    rw [gap,column_red]
  rw [← sum_mul,c.norm,one_mul]

theorem at_proj (c : Law (rows (P d n)) p) (m : redValue d n ≤ otherValue d n) :
    mean (ground (rows (P d n))) p (gap d n) ≤ otherValue d n := by
  refine le_trans (b := ∑ y ∈ ground (rows (P d n)), p y * otherValue d n) ?_ ?_
  · apply sum_le_sum
    rintro ⟨i,y⟩ _
    apply mul_le_mul_of_nonneg_left _ (c.pos _)
    cases y with
    | none => rw [gap,column_red];exact m
    | some j => exact (column_other i j).le
  rw [← sum_mul,c.norm,one_mul]

theorem gap_score (d n : ℕ) (y : U d n) :
    gap d n y = score (rows (F d n)) (fun _ => 1) (some y) := by
  unfold gap column score rows
  simp only [Int.cast_sum,one_mul]
  exact (sum_coe_sort _ (fun S => (sign (some y) S:ℝ))).symm

structure Counter (d n : ℕ) (t : ℝ) : Prop where
  union_closed : Closed (F d n)
  empty : ∅ ∈ F d n
  nontrivial : ∀ y, {y} ∉ F d n
  pivot : 0 < (hit (F d n) none).card ∧ (F d n).card ≤ 2 * (hit (F d n) none).card
  avoid : ∀ S, tag false S ∈ F d n ↔ S ∈ B d n
  projection : ∀ S, S ∈ P d n ↔ tag false S ∈ F d n ∨ tag true S ∈ F d n
  repeated : tag false (red d n) ∈ F d n ∧ tag true (red d n) ∈ F d n
  laws : (∃ q, Common (rows (B d n)) q) ∧ ∃ p, Common (rows (P d n)) p
  loss : ∀ q p, Law (rows (B d n)) q → Law (rows (P d n)) p →
    t * mean (ground (rows (B d n))) q (gap d n) +
    (1-t) * mean (ground (rows (P d n))) p (gap d n) < 0

theorem obstruction (d n : ℕ) (hd : 0 < d) (ht : t ≤ 1)
    (m : redValue d n ≤ otherValue d n)
    (k : t * redValue d n + (1-t) * otherValue d n < 0) :
    Counter d n t := by
  have a : red d n ∈ B d n := by simp [B]
  have first : tag false (red d n) ∈ F d n := (slices _).1.mpr a
  have second : tag true (red d n) ∈ F d n :=
    (slices _).2.mpr (mem_erase.mpr ⟨red_ne d n,b_sub d n a⟩)
  refine ⟨closed d n,?_,no_single d n,?_,fun _ => (slices _).1,projected,
    ⟨first,second⟩,⟨⟨_,b_law d n⟩,⟨_,p_law n ⟨0,hd⟩⟩⟩,?_⟩
  · simpa [tag] using (slices (d := d) (n := n) ∅).1.mpr (by simp [B])
  · have h := p_count d n
    have i : (2:ℕ) ≤ 2^d+1 := by have := Nat.two_pow_pos d; omega
    have j : (4:ℕ) ≤ (2^d+1)^(n+2) := by
      calc
        4 = (2:ℕ)^2 := by decide
        _ ≤ (2^d+1)^2 := Nat.pow_le_pow_left i _
        _ ≤ (2^d+1)^(n+2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [size,pivot_count]
    omega
  intro u v l c
  rw [at_red l]
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (at_proj c m) (sub_nonneg.mpr ht))) k

theorem no_fixed_share (t : ℝ) (a : 0 < t) (b : t ≤ 1) : ∃ d n, Counter d n t := by
  obtain ⟨d,n,h,e,f,k⟩ := dimensions t a
  exact ⟨d,n,obstruction d n h b (e.le.trans f.le) k⟩

theorem equal_share : Counter 2 3 (1/2) := by
  apply obstruction <;> norm_num [redValue,otherValue]
end
end Frankl.Palette
