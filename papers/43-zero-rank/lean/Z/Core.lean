module
public import Z.Circle
public import Z.Rank
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset
variable {m : ℕ} [NeZero m] {U : Type} [DecidableEq U]

def lamp (P : Finset U) (i : U) : ℚ := if i ∈ P then 1 else 0
def core (m : ℕ) [NeZero m] (S : Finset ℕ) (P : Finset U) : Mat (Fin m ⊕ U) :=
  fromBlocks (circ m S) 0 0 (diagonal (lamp P))

theorem core_binary (S : Finset ℕ) (P : Finset U) :
    Sign (encode (core m S P)) := by
  intro i j
  cases i <;> cases j <;> simp [encode,core,circ,diagonal_apply,lamp] <;>
    split_ifs <;> norm_num <;> grind

theorem core_symm (S : Finset ℕ) (P : Finset U) (z : Fin m) (e : Equiv.Perm U)
    (he : ∀ j, e j ∈ P ↔ j ∈ P) :
    let g := Equiv.sumCongr (Equiv.subRight z) e
    ∀ i j, encode (core m S P) (g i) (g j) = encode (core m S P) i j := by
  intro g i j
  cases i <;> cases j <;> simp [encode,core,g,circ,Equiv.subRight_apply,diagonal_apply,lamp,he,
    show ∀ a b : Fin m, a-z-(b-z)=a-b from fun a b => by abel]

variable [Fintype U]
theorem core_rank (S : Finset ℕ) (P : Finset U) :
    (core m S P).rank = (circ m S).rank + #P := by
  rw [core,separated,rank_diagonal,Fintype.card_subtype]
  simp [lamp]

theorem core_regular (S : Finset ℕ) (h : 0 ∈ S) (hu : 2 ≤ Fintype.card U) :
    (encode (core m S (univ : Finset U))).rank = (circ m S).rank + Fintype.card U := by
  let c : ℚ := ∑ i : Fin m, if i.val ∈ S then (1:ℚ) else 0
  have hc : 0 < c := by
    refine sum_pos' (fun i _ => by split <;> norm_num) ⟨0,mem_univ _,?_⟩
    simp [h]
  let v : Fin m ⊕ U → ℚ := Sum.elim (fun _ => c⁻¹) (fun _ => 1)
  have he : core m S (univ : Finset U) *ᵥ v = 1 := by
    rw [core,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
    ext j
    cases j with
    | inl i =>
      have e : (∑ j : Fin m, circ m S i j) = c :=
        Equiv.sum_comp (Equiv.subLeft i) (fun j => if j.val ∈ S then 1 else 0)
      change ∑ j : Fin m, circ m S i j * c⁻¹ = 1
      rw [← sum_mul,e,mul_inv_cancel₀ hc.ne']
    | inr i => simp [v, mulVec, dotProduct,diagonal_apply,lamp]
  have hn : (∑ i, v i) ≠ 2 := by
    rw [Fintype.sum_sum_type]
    simp [v]
    have hu' : (2:ℚ) ≤ Fintype.card U := by exact_mod_cast hu
    have : (0:ℚ) < m * c⁻¹ := by have := NeZero.pos m; positivity
    linarith
  rw [rank_regular _ v he hn,core_rank,card_univ]

theorem core_inactive (S : Finset ℕ) (P : Finset U) (h : #P < Fintype.card U) :
    (encode (core m S P)).rank = (circ m S).rank + #P + 1 := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (show #P < #univ by simpa)
  rw [rank_blank _ (Sum.inr j),core_rank]
  · rintro (i|i)
    · rfl
    · by_cases e : i = j <;> simp [core,lamp,e,hj]
  · rintro (i|i)
    · rfl
    · simp [core,diagonal_apply,lamp,hj]

theorem core_empty (P : Finset U) :
    (encode (core m ∅ P)).rank = #P + 1 := by
  have he : circ m ∅ = 0 := by ext; simp [circ]
  rw [rank_blank _ (Sum.inl 0),core_rank,he,rank_zero,zero_add]
  all_goals rintro (i|i) <;> simp [core,he]

theorem core_exists (a b : ℕ) (hm : m=2^a) (hb : b ≤ m) (P : Finset U)
    (h : b=0 ∨ #P < Fintype.card U ∨ 2 ≤ Fintype.card U) :
    ∃ S, (encode (core m S P)).rank =
      b + #P + if b = 0 ∨ #P < Fintype.card U then 1 else 0 := by
  cases b with
  | zero => exact ⟨∅,by simp [core_empty]⟩
  | succ b =>
    obtain ⟨S,T,ht⟩ := tiles (a:=m-(b+1)) (b:=b) a (by omega)
    rw [← hm] at ht
    have hr := rankCirc ht (by omega)
    refine ⟨S,?_⟩
    by_cases hp : #P < Fintype.card U
    · simp [hp,core_inactive _ _ hp,hr]
    have hu : 2 ≤ Fintype.card U := by omega
    have he : P=univ := eq_univ_of_card P (by have := card_le_univ P; omega)
    rw [ite_eq_right (by omega),he,core_regular _ ht.zeroS hu,hr,card_univ,add_zero]
