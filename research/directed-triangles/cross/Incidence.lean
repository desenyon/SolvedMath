import TipBudget

/-! Coefficients for the diagram with the additional edge u→v.
The eight Boolean arguments encode four outgoing edges and four
missing incoming edges at a single vertex of L. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical

def bit (a : Bool) : ℤ := if a then 1 else 0

def fee (f g c : Bool) := 4 * bit (f || g) + 6 * bit (f && !c)

def bill (A B C D E F G H : Bool) :=
  let s := A || B || C || D
  2*bit s + 3*fee s F B + fee s (E || H) (A || D) +
    2*fee s (E || F || G) (A || B || C)

set_option maxHeartbeats 1200000 in
theorem bill_le : ∀ A B C D E F G H : Bool,
    (A → E ∧ F ∧ G) → (B → F ∧ G) → (C → G ∧ H) → (D → H) →
    bill A B C D E F G H ≤ 12*bit E + 21*bit F + 12*bit G + 54*bit H + 18*bit D := by
  decide +kernel

def flag (P : Prop) : Bool := decide P

@[simp] theorem flag_iff {P : Prop} : flag P = true ↔ P := by simp [flag]
theorem flag_or (P Q : Prop) : flag (P ∨ Q) = (flag P || flag Q) := by
  rw [Bool.eq_iff_iff]; simp
theorem flag_and (P Q : Prop) : flag (P ∧ Q) = (flag P && flag Q) := by
  rw [Bool.eq_iff_iff]; simp
theorem flag_not (P : Prop) : flag (¬P) = !flag P := by
  by_cases h : P <;> simp [flag,h]

variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u v w z : V}

def pays (r : V → V → Prop) (x y : V) (D : Finset V) (i : V) :=
  4*bit (flag (i ∈ joined r x y D)) + 6*bit (flag (i ∈ elsewhere r x y D))

omit [Fintype V] in
theorem weighted_bits (p : V → ℤ) {S L : Finset V} (sub : S ⊆ L) :
    weight p S = ∑ i ∈ L, bit (flag (i ∈ S)) * p i := by
  have e : L.filter (· ∈ S) = S := by ext i; simp [and_iff_right_of_imp (fun m => sub m)]
  conv => lhs; unfold weight; rw [← e,sum_filter]
  simp [bit,ite_mul]

theorem pays_sum (p : V → ℤ) (r : V → V → Prop) (x y : V) (D : Finset V) :
    charge r p x y D = ∑ i ∈ incoming r x, pays r x y D i * p i := by
  have j : joined r x y D ⊆ incoming r x := by
    refine union_subset (filter_subset _ _) ?_
    intro i hi
    obtain ⟨_,_,ix,_⟩ := mem_uncovered.mp hi
    exact mem_incoming.mpr ix
  have e : elsewhere r x y D ⊆ incoming r x := sdiff_subset.trans (filter_subset _ _)
  rw [charge,weighted_bits p j,weighted_bits p e,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [pays,add_mul,mul_assoc]

theorem pays_eq (r : V → V → Prop) (x y : V) (D : Finset V) (i : V) :
    pays r x y D i = fee (flag (i ∈ crossInto r x (firstNeighbors r y)))
      (flag (i ∈ uncovered r x D)) (flag (i ∈ crossInto r x D)) := by
  simp only [pays,joined,elsewhere,mem_union,mem_sdiff,flag_or,flag_and,flag_not,fee]

theorem Tip.row (t : Tip r y u v w z) (k : Packed r) (e : r u v) {i : V} (ix : r i x) :
    2 * bit (flag (i ∈ crossInto r x (firstNeighbors r y))) +
    3 * pays r x y {v} i + pays r x y {u,z} i + 2 * pays r x y {u,v,w} i ≤
    12*bit (flag (i ∈ absent r x u)) + 21*bit (flag (i ∈ absent r x v)) +
    12*bit (flag (i ∈ absent r x w)) + 54*bit (flag (i ∈ absent r x z)) +
    18*bit (flag (i ∈ crossInto r x {z})) := by
  have b := bill_le (flag (r i u)) (flag (r i v)) (flag (r i w)) (flag (r i z))
    (flag (¬r u i)) (flag (¬r v i)) (flag (¬r w i)) (flag (¬r z i))
  simp only [flag_iff] at b
  have g := b
    (fun iu => ⟨k.oriented.asymmetric iu,fun vi => k.free ⟨i,u,v,iu,e,vi⟩,
      fun wi => k.free ⟨i,u,w,iu,t.uw,wi⟩⟩)
    (fun iv => ⟨k.oriented.asymmetric iv,fun wi => k.free ⟨i,v,w,iv,t.vw,wi⟩⟩)
    (fun iw => ⟨k.oriented.asymmetric iw,fun zi => k.free ⟨i,w,z,iw,t.wz,zi⟩⟩)
    (fun iz => k.oriented.asymmetric iz)
  simp only [pays_eq,t.cover,crossInto,mem_filter,mem_incoming,ix,true_and,
    mem_uncovered,mem_absent,exists_mem_insert,mem_singleton,exists_eq_left,flag_or]
  simpa only [bill,Bool.or_assoc] using g

end
end Triangle.Strict
