module
public import N.Scan

@[expose] public section
namespace DM
open Set

def decode (x : ℕ) : Set Pt := {i | x.testBit i.val = true}
def Family (A : Set Pt) := ∃ x, book.testBit x = true ∧ decode x = A

def replaceOne (S : Set Pt) (i j : Pt) := insert j (S \ {i})

theorem bit_add {x i : ℕ} (h : x.testBit i = false) (j : ℕ) :
    (2^i+x).testBit j = (decide (j = i) || x.testBit j) := by
  induction i generalizing x j with
  | zero =>
    cases j with
    | zero => rw [Nat.testBit_two_pow_add_eq,h]; rfl
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ]
      simp only [Nat.testBit_zero,decide_eq_false_iff_not] at h
      rw [show (2^0+x)/2 = x/2 by simp; omega]
      simp
  | succ i ih =>
    cases j with
    | zero => exact Nat.testBit_two_pow_add_gt (Nat.zero_lt_succ i) x
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ]
      rw [Nat.testBit_succ] at h
      rw [show (2^(i+1)+x)/2 = 2^i+x/2 by rw [pow_succ]; omega,ih h]
      simp

theorem insert_bit {x : ℕ} {i : Pt} (h : i ∉ decode x) :
    decode (2^i.val+x) = insert i (decode x) := by
  have q : x.testBit i.val = false := Bool.eq_false_iff.mpr h
  ext j
  simp [decode,bit_add q,Fin.ext_iff]

theorem delete_bit {x : ℕ} {i : Pt} (h : i ∈ decode x) :
    decode (x-2^i.val) = decode x \ {i} := by
  have p : x.testBit i.val = true := h
  have z := Nat.add_sub_of_le (Nat.ge_two_pow_of_testBit p)
  have q : (x-2^i.val).testBit i.val = false := by
    have u := Nat.testBit_two_pow_add_eq (x-2^i.val) i.val
    rw [z,p] at u
    simpa using u.symm
  have a : i ∉ decode (x-2^i.val) := by simp [decode,q]
  have e := insert_bit a
  rw [z] at e
  rw [e]
  ext j
  simp
  grind

theorem change_set {i j : Pt} {x : ℕ} (h : i ∈ decode x) (t : j ∉ decode x) :
    decode (2^j.val + x - 2^i.val) = replaceOne (decode x) i j := by
  rw [Nat.add_sub_assoc (Nat.ge_two_pow_of_testBit (show x.testBit i.val = true from h))]
  have w : j ∉ decode (x-2^i.val) := by rw [delete_bit h]; exact fun v => t v.1
  rw [insert_bit w,delete_bit h]
  rfl

theorem edge_sound {x y : ℕ} {i j : Pt} {m : ℕ} (e : edge x i j m = true)
    (p : m.testBit y = true) (u : i ∈ decode x \ decode y) (v : j ∈ decode y \ decode x) :
    Family (replaceOne (decode x) i j) ∧ Family (replaceOne (decode y) j i) := by
  have z : m ≠ 0 := by intro h; simp [h] at p
  simp only [edge,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,or_iff_not_imp_left] at e
  obtain ⟨a,b⟩ := e z
  refine ⟨⟨_,a,change_set u.1 v.2⟩,⟨2^i.val+y-2^j.val,?_,change_set v.1 u.2⟩⟩
  have h := congrArg (fun t : ℕ => t.testBit y) b
  simp only [Nat.testBit_and,p,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true] at h
  exact h.2.2

theorem scan_sound {f : Pt → ℕ} {l : List Pt} {t : ℕ} (h : scan f l t = true) (y : ℕ) :
    (t.testBit y = true ↔ ∃ i ∈ l, (f i).testBit y = true) ∧
    ∀ i ∈ l, ∀ j ∈ l, (f i).testBit y = true → (f j).testBit y = true → i = j := by
  induction l generalizing t with
  | nil =>
    simp [scan] at h
    simp [h]
  | cons a l ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨eq,un⟩ := ih h.2
    rw [Nat.testBit_xor] at eq
    have d := congrArg (fun n : ℕ => n.testBit y) h.1
    simp only [Nat.testBit_and] at d
    have sep : (f a).testBit y = true → ∀ i ∈ l, (f i).testBit y ≠ true := by
      intro ha i hi p
      have g := eq.mpr ⟨i,hi,p⟩
      simp [ha] at d
      simp [ha,d] at g
    constructor
    · simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ←eq]
      cases u : (f a).testBit y <;> simp [u] at d ⊢
      exact d
    intro i hi j hj p q
    rcases List.mem_cons.mp hi with rfl|hi2 <;> rcases List.mem_cons.mp hj with rfl|hj2
    · rfl
    · exact (sep p j hj2 q).elim
    · exact (sep q i hi2 p).elim
    · exact un i hi2 j hj2 p q

theorem mem_vertices : ∀ i : Pt, i ∈ vertices := by decide
