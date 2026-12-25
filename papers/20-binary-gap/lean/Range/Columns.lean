module
public import Range.Algebra
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace BinaryRange
open Finset Equiv

variable {R : Type*} [CommRing R]

def Makes (P : R → Prop) (m : ℕ) (a : R) :=
  ∃ l : List R, l.length=m ∧ (∀ x ∈ l, P x) ∧ l.prod=a

namespace Makes
variable {P Q : R → Prop} {m n : ℕ} {a b : R}

theorem empty (P : R → Prop) : Makes P 0 1 := ⟨[],by simp⟩

theorem one (ha : P a) : Makes P 1 a := ⟨[a],by simp [ha]⟩

theorem mul (ha : Makes P m a) (hb : Makes P n b) : Makes P (m+n) (a*b) := by
  obtain ⟨l,rfl,h,rfl⟩ := ha
  obtain ⟨r,rfl,g,rfl⟩ := hb
  refine ⟨l++r,List.length_append,?_,List.prod_append⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (g t)

theorem weaken (ha : Makes P m a) (h : ∀ z, P z → Q z) : Makes Q m a := by
  obtain ⟨l,rfl,g,rfl⟩ := ha
  exact ⟨l,rfl,fun t ht => h _ (g _ ht),rfl⟩

theorem pow (ha : Makes P m a) (r : ℕ) : Makes P (r*m) (a^r) := by
  induction r with
  | zero => simpa using empty P
  | succ r ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul ha

theorem absorb (ha : Makes P m a) {u z : R} (h : ∀ t, P t → u*t = u*z) :
    u*a = u*z^m := by
  obtain ⟨l,rfl,g,rfl⟩ := ha
  induction l with
  | nil => simp
  | cons x l ih =>
    have hi := ih (fun t ht => g t (List.mem_cons_of_mem x ht))
    rw [List.prod_cons,List.length_cons,pow_succ,← mul_assoc,h _ (g x (by simp)),
        mul_right_comm,hi,mul_assoc]

end Makes

variable {I : Type*} [Fintype I] [DecidableEq I]
def Column (a : Box I) : Prop :=
  ∃ f : I → ℤ, (∀ i, f i=1 ∨ f i= 0) ∧ a = ∑ i, (f i : Box I) * var i

def Realized (I : Type*) [Fintype I] [DecidableEq I] (p : ℤ) : Prop :=
  ∃ A : Matrix I I ℤ, (∀ i j, A i j=1 ∨ A i j= 0) ∧ A.permanent=p

theorem transport {J : Type*} [Fintype J] [DecidableEq J] (e : I ≃ J)
    {p : ℤ} (h : Realized I p) : Realized J p := by
  obtain ⟨A,hA,rfl⟩ := h
  refine ⟨A.submatrix e.symm e.symm,fun i j => hA _ _,?_⟩
  rw [Matrix.permanent,Matrix.permanent]
  symm
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Matrix.submatrix_apply,Equiv.permCongr_apply]

theorem finish {m : ℕ} {a : Box I} (h : Makes Column m a) (hm : m=Fintype.card I) :
    ∃ p : ℤ, Realized I p ∧ a=(p:Box I)*volume I := by
  obtain ⟨l,rfl,g,rfl⟩ := h
  let e := Fintype.equivFinOfCardEq (α:=I) hm.symm
  have hc (j : I) := g (l.get (e j)) (List.get_mem l _)
  unfold Column at hc
  choose f hf he using hc
  let A : Matrix I I ℤ := Matrix.of fun i j => f j i
  refine ⟨A.permanent,⟨A,fun i j => hf j i,rfl⟩,?_⟩
  rw [← expansion]
  calc
    l.prod = ∏ i, l.get i := by simp
    _ = _ := (Fintype.prod_equiv e _ _ (fun i => (he i).symm)).symm

end BinaryRange
