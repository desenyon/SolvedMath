import Triangle.Weighted
import Mathlib.Tactic.Linarith

/-! A triangle transversal in an orientation with few missing pairs
cannot be too small. The recursive step uses the second-neighborhood
theorem in the induced triangle-free subgraph. -/
open Finset Triangle OAI.SeymourSecondNeighborhood
namespace Packing
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    {s : Finset V} {d : ℕ}

def Free (r : V → V → Prop) (s : Finset V) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → ¬ r c a

/-- Count both orders of each missing pair. -/
def missing (r : V → V → Prop) (s : Finset V) :=
  ∑ v ∈ s, (neutral r v ∩ s).card

theorem witness (hr : IsOriented r) (h : Free r s) (ne : s.Nonempty) :
    ∃ v ∈ s, (firstNeighbors r v ∩ s).card ≤ (neutral r v ∩ s).card := by
  let R : V → V → Prop := fun a b => a ∈ s ∧ b ∈ s ∧ r a b
  have o : IsOriented R := ⟨fun v e => hr.loopless v e.2.2,
    fun e f => hr.asymmetric e.2.2 f.2.2⟩
  have u : ¬ HasTriangle R := by
    rintro ⟨a,b,c,ab,bc,ca⟩
    exact h a ab.1 b bc.1 c ca.1 ab.2.2 bc.2.2 ca.2.2
  obtain ⟨x,hx⟩ := ne
  obtain ⟨v,hv,g⟩ := weighted o u (fun i => if i ∈ s then 1 else 0) ⟨x,by simp [hx]⟩
  have a : v ∈ s := by by_contra n;simp [n] at hv
  have t : (firstNeighbors R v).filter (fun i => i ∈ s) = firstNeighbors r v ∩ s := by
    ext y
    simp [R,a,and_comm,and_left_comm]
  have z : (neutral R v).filter (fun i => i ∈ s) = neutral r v ∩ s := by
    ext y
    by_cases hy : y ∈ s <;> simp [R,a,hy]
  simp only [sum_boole,t,z] at g
  exact ⟨v,a,g⟩

theorem count_erase {v : V} (hv : v ∈ s) :
    missing r s = missing r (s.erase v) + 2*(neutral r v ∩ s).card := by
  have e (i : V) : (neutral r i ∩ s).card = (neutral r i ∩ s.erase v).card +
      (if i ∈ neutral r v then 1 else 0) := by
    have b : (neutral r i ∩ s).erase v = neutral r i ∩ s.erase v := by
      ext; simp [and_left_comm]
    have l : v ∈ neutral r i ∩ s ↔ i ∈ neutral r v := by
      simp [hv,ne_comm,and_comm]
    rw [← b]
    by_cases q : i ∈ neutral r v
    · rw [ite_eq_left q,card_erase_add_one (l.mpr q)]
    rw [ite_eq_right q,erase_eq_of_notMem (mt l.mp q),add_zero]
  have a : (s.erase v).filter (fun i => i ∈ neutral r v) = neutral r v ∩ s := by
    ext i
    simp [and_comm,and_left_comm,and_assoc]
  unfold missing
  rw [← sum_erase_add _ _ hv]
  simp_rw [e]
  rw [sum_add_distrib,sum_boole,a]
  simp only [show v ∉ neutral r v from by simp,ite_false,add_zero]
  have l : neutral r v ∩ s.erase v = neutral r v ∩ s := by ext i;simp [and_assoc,and_comm,and_left_comm]
  rw [l]
  simp only [Nat.cast_id]
  omega

theorem residual (hr : IsOriented r) (h : Free r s) (ne : s.Nonempty)
    (deg : ∀ v ∈ s, d ≤ (firstNeighbors r v ∩ s).card) : d*(d+1) ≤ missing r s := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    obtain ⟨v,hv,g⟩ := witness hr h ne
    have l := deg v hv
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.zero_lt_of_lt l)
    have t : (s.erase v).Nonempty := ⟨b,mem_erase.mpr
      ⟨fun e => hr.loopless v (by have u : r v b := mem_firstNeighbors.mp (mem_inter.mp hb).1; rwa [e] at u),
       (mem_inter.mp hb).2⟩⟩
    have u := erase_subset v s
    have a : Free r (s.erase v) := fun i hi j hj k hk => h i (u hi) j (u hj) k (u hk)
    have m (i) (hi : i ∈ s.erase v) : d ≤ (firstNeighbors r i ∩ s.erase v).card := by
      have e : firstNeighbors r i ∩ s.erase v = (firstNeighbors r i ∩ s).erase v := by
        ext; simp [and_left_comm]
      rw [e]
      have q := card_le_card (show firstNeighbors r i ∩ s ⊆
          insert v ((firstNeighbors r i ∩ s).erase v) from by
        intro j hj
        by_cases b : j = v
        · simp [b]
        exact mem_insert_of_mem (mem_erase.mpr ⟨b,hj⟩))
      have := card_insert_le v ((firstNeighbors r i ∩ s).erase v)
      have := deg i (u hi)
      omega
    rw [count_erase hv]
    nlinarith only [l,g,ih a t m]

theorem all_pairs (hr : IsOriented r) (deg : ∀ v, d ≤ (firstNeighbors r v).card) :
    missing r univ + 2*Fintype.card V*d + Fintype.card V ≤ Fintype.card V * Fintype.card V := by
  have eq : ∑ i, (incoming r i).card = ∑ i, (firstNeighbors r i).card := by
    have u (i) : (incoming r i).card = ∑ j, if r j i then 1 else 0 := by
      rw [sum_boole];simp [incoming,firstNeighbors]
    have t (i) : (firstNeighbors r i).card = ∑ j, if r i j then 1 else 0 := by
      rw [sum_boole];simp [firstNeighbors]
    simp_rw [u,t]
    rw [sum_comm]
  have p := sum_congr (s₁ := univ) rfl (fun i _ => partition hr i)
  have q := sum_le_sum (s := univ) (fun i _ => deg i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,eq,mul_one] at p q
  simp only [missing,inter_univ]
  linarith only [p,q]

theorem removal [Nonempty V] (hr : IsOriented r) (deg : ∀ v, d ≤ (firstNeighbors r v).card)
    (H : Finset V) (h : Free r (univ \ H)) :
    (d-H.card)*(d-H.card+1) + 2*Fintype.card V*d + Fintype.card V ≤ Fintype.card V * Fintype.card V := by
  have bound : (d-H.card)*(d-H.card+1) ≤ missing r univ := by
    by_cases k : d ≤ H.card
    · simp [Nat.sub_eq_zero_of_le k]
    have u (i : V) : d-H.card ≤ (firstNeighbors r i ∩ (univ \ H)).card := by
      have c : firstNeighbors r i ⊆ (firstNeighbors r i ∩ (univ \ H)) ∪ H := by
        intro j hj
        by_cases n : j ∈ H
        · exact mem_union_right _ n
        simp [n,hj]
      have := (deg i).trans ((card_le_card c).trans (card_union_le _ _))
      omega
    obtain ⟨i⟩ := ‹Nonempty V›
    have a : (univ \ H).Nonempty := by
      obtain ⟨j,hj⟩ := card_pos.mp ((Nat.sub_pos_of_lt (not_le.mp k)).trans_le (u i))
      exact ⟨j,(mem_inter.mp hj).2⟩
    apply (residual hr h a (fun j _ => u j)).trans
    unfold missing
    apply le_trans (sum_le_sum (s := univ \ H)
      (fun j _ => card_le_card (inter_subset_inter (Subset.refl (neutral r j)) (subset_univ _))))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right bound _) _) (all_pairs hr deg)
end
end Packing
