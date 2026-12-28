module
public import D.Deletion
public import D.Failure

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : M I J} {x : V I} {l k n b : ℕ}

theorem Quiet.project (h : Quiet A l x) :
    x ⬝ᵥ omitV A l = x ⬝ᵥ walk A l := by
  induction l generalizing I J with
  | zero => congr 1; ext i; simp [omitV,parity_zero,walk]
  | succ l ih =>
    have a : Quiet Aᵀ l (x ᵥ* A) := by
      intro i hi
      rw [← dotProduct_mulVec]
      exact h (i+1) (by omega)
    have e : x ⬝ᵥ (1 : V I) = 0 := h 0 (by omega)
    rw [omit_step,dotProduct_add,dotProduct_smul,e,smul_zero,_root_.zero_add,
      dotProduct_mulVec,ih a,← dotProduct_mulVec,walk]

def blend (A : M I J) (n : ℕ) (a : ℕ → F) : V I :=
  ∑ l ∈ range (n+1), a l • omitV A l

def Leading (n d : ℕ) (a : ℕ → F) : Prop :=
  d ≤ n ∧ a d = 1 ∧ ∀ i, d < i → i ≤ n → a i = 0

theorem Leading.dot {a : ℕ → F} (ha : Leading n l a) (h : Quiet A l x) :
    x ⬝ᵥ blend A n a = x ⬝ᵥ walk A l := by
  rw [blend,dotProduct_sum,sum_eq_single_of_mem l (mem_range.mpr (by have := ha.1; omega))]
  · rw [ha.2.1,one_smul,h.project]
  intro j hj e
  have := mem_range.mp hj
  rcases lt_or_gt_of_ne e with g | g
  · have u : Quiet A j x := fun i hi => h i (by omega)
    rw [dotProduct_smul,u.project,h _ g,smul_zero]
  rw [ha.2.2 _ g (by omega),zero_smul,dotProduct_zero]

theorem Leading.thin {a : ℕ → F} (h : Leading n (k+1) a)
    (hw : wt (blend A n a) ≤ b) (hg : Good A k) : Thin k b A := by
  let w := blend A n a
  obtain ⟨c,hc⟩ := spans A (k+1) (fun i hi => (hg i (by omega)).1) (walk A (k+1)-w)
    (by intro x hx; rw [dotProduct_sub,h.dot hx,sub_self])
  refine ⟨c,w,hw,hg,?_⟩
  rw [target,← hc,add_sub_cancel]

omit [DecidableEq I] [DecidableEq J] in
theorem full_wt (I : Type) [Fintype I] : wt (1 : V I) = Fintype.card I := by simp [wt]

theorem leading_bound {d : ℕ} {a : ℕ → F} (h : Leading n d a)
    (hi : 32*b ≤ Fintype.card I) (hj : 32*b ≤ Fintype.card J)
    (ei : 0 < Fintype.card I)
    (ki : 2*d ≤ Fintype.card I) (kj : 2*d ≤ Fintype.card J) :
    2^b * count (fun A : M I J => wt (blend A n a) ≤ b) ≤ 2*d*Fintype.card (M I J) := by
  cases d with
  | zero =>
    have e (A : M I J) : blend A n a = 1 := by
      rw [blend,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · rw [h.2.1,one_smul]
        ext i
        simp [omitV,parity_zero]
      intro j hj he
      have := mem_range.mp hj
      rw [h.2.2 j (by omega) (by omega),zero_smul]
    unfold count
    have hne : ¬ Fintype.card I ≤ b := by omega
    simp [e,full_wt,hne]
  | succ k =>
    apply le_trans _ ((rare_bound hi hj ki kj).trans
      (Nat.mul_le_mul_right _ (by omega : 2*k+1 ≤ 2*(k+1))))
    apply Nat.mul_le_mul_left
    apply count_le
    intro A hA
    exact or_iff_not_imp_left.mpr fun g => h.thin hA (not_not.mp g)
