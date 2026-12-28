module
public import D.Sparse

@[expose] public section
noncomputable section
namespace Dyadic
open Finset Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {k b : ℕ}

theorem transpose_count (P : M J I → Prop) :
    count (fun A : M I J => P Aᵀ) ≤ count P :=
  count_inj Matrix.transpose (fun _ h => h) (fun _ _ _ _ h => congrArg Matrix.transpose h)

theorem total_swap (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Fintype.card (M J I) = Fintype.card (M I J) :=
  Fintype.card_congr ⟨transpose,transpose,transpose_transpose,transpose_transpose⟩

theorem good0 (A : M I J) (hi : 0 < Fintype.card I) (hj : 0 < Fintype.card J) :
    Good A 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hj
  intro k hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  refine ⟨⟨Pi.single i 1,fun l hl => by omega,?_⟩,
    ⟨Pi.single j 1,fun l hl => by omega,?_⟩⟩ <;> simp [walk,single_dotProduct]

omit [DecidableEq J] in
theorem fail_next (A : M I J) (h : ¬ Good A (k+1)) (b : ℕ) :
    (¬ Good A k) ∨ Thin k b A ∨ Thin k b Aᵀ := by
  by_cases g : Good A k
  · right
    by_cases a : ∃ x, Test A (k+1) x
    · have d : ¬ ∃ y, Test Aᵀ (k+1) y := by
        intro y
        apply h
        intro i hi
        rcases hi.eq_or_lt with rfl | lt
        · exact ⟨a,y⟩
        exact g i (by omega)
      obtain ⟨c,hc⟩ := lost g.swap d
      exact Or.inr ⟨c,0,by simp [wt_zero],hc⟩
    obtain ⟨c,hc⟩ := lost g a
    exact Or.inl ⟨c,0,by simp [wt_zero],hc⟩
  exact Or.inl g

theorem good_bound (hi : 32*b ≤ Fintype.card I) (hj : 32*b ≤ Fintype.card J)
    (ei : 0 < Fintype.card I) (ej : 0 < Fintype.card J)
    (ki : 2*k ≤ Fintype.card I) (kj : 2*k ≤ Fintype.card J) :
    2^b * count (fun A : M I J => ¬ Good A k) ≤ 2*k*Fintype.card (M I J) := by
  induction k with
  | zero =>
    have e : count (fun A : M I J => ¬ Good A 0) = 0 := by
      unfold count
      apply card_eq_zero.mpr
      ext A
      simp [good0 A ei ej]
    simp [e]
  | succ k ih =>
    have e := count_le (fun (A : M I J) h => fail_next (k:=k) A h b)
    apply (Nat.mul_le_mul_left _ (e.trans (count_or _ _))).trans
    rw [Nat.mul_add, Nat.mul_succ 2, Nat.add_mul]
    apply Nat.add_le_add (ih (by omega) (by omega))
    apply (Nat.mul_le_mul_left _ (count_or _ _)).trans
    rw [Nat.mul_add,two_mul]
    apply Nat.add_le_add (thin_bound hi ki)
    apply (Nat.mul_le_mul_left _ (transpose_count _)).trans
    exact (thin_bound hj kj).trans_eq (total_swap I J)

def Rare (k b : ℕ) (A : M I J) := (¬ Good A k) ∨ Thin k b A

theorem rare_bound (hi : 32*b ≤ Fintype.card I) (hj : 32*b ≤ Fintype.card J)
    (ki : 2*(k+1) ≤ Fintype.card I) (kj : 2*(k+1) ≤ Fintype.card J) :
    2^b * count (Rare k b : M I J → Prop) ≤ (2*k+1)*Fintype.card (M I J) := by
  unfold Rare
  apply (Nat.mul_le_mul_left _ (count_or _ _)).trans
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (good_bound hi hj (by omega) (by omega) (by omega) (by omega))
    (thin_bound hi ki)
