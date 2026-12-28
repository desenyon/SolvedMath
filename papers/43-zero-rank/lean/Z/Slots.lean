module
public import Z.Cancel
@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset Equiv

theorem relabel {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (e : Fin n ≃ I) (A : Mat I) :
    (A.submatrix e e).permanent = A.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  simp [permCongr_apply]

variable {m k n r : ℕ} [NeZero m]

theorem tail_size (m k : ℕ) :
    Fintype.card (Tail m k) = m-1 + k*(2*m) := by
  simp [Tail,Singles,Extras]

theorem select_slots (u : ℕ) (hu : 1 ≤ u) (hv : u ≤ m+Fintype.card (Tail m k)) :
    ∃ (P : Finset (Tail m k)) (b : ℕ), b ≤ m ∧
      (∀ s : Fin m, ∀ j, turnTail s k j ∈ P ↔ j ∈ P) ∧
      (b=0 ∨ #P < Fintype.card (Tail m k) ∨ 2 ≤ Fintype.card (Tail m k)) ∧
      u = b + #P + if b=0 ∨ #P < Fintype.card (Tail m k) then 1 else 0 := by
  have hm := NeZero.pos m
  rw [tail_size] at hv
  let t := (u-1)/(2*m)
  have tl : t*(2*m) < u := by
    have := Nat.div_mul_le_self (u-1) (2*m)
    unfold t; omega
  have th : u ≤ t*(2*m)+2*m := by
    have e := Nat.mod_add_div (u-1) (2*m)
    rw [mul_comm (2*m)] at e
    have := Nat.mod_lt (u-1) (show 0<2*m by omega)
    unfold t; omega
  have tk : t ≤ k := by
    by_contra! ht
    have e := Nat.mul_le_mul_right (2*m) (show k+1≤t by omega)
    rw [Nat.add_mul,one_mul] at e
    omega
  have dk := Nat.mul_le_mul_right (2*m) tk
  obtain ⟨F,_,hf⟩ := exists_subset_card_eq (show t ≤ #(univ : Finset (Fin k)) by simpa)
  let G := F ×ˢ (univ : Finset (Fin (2*m)))
  have hg : #G = t*(2*m) := by simp [G,hf]
  let N := (∅ : Finset (Singles m)).disjSum G
  let Y := (univ : Finset (Singles m)).disjSum G
  have hn : #N = t*(2*m) := by simp [N,hg]
  have hy : #Y = m-1+t*(2*m) := by simp [Y,Singles,hg]
  have cn (s : Fin m) (j : Tail m k) : turnTail s k j ∈ N ↔ j ∈ N := by
    cases j <;> simp [N,G,turnTail]
  have cy (s : Fin m) (j : Tail m k) : turnTail s k j ∈ Y ↔ j ∈ Y := by
    cases j <;> simp [Y,G,turnTail]
  rw [tail_size]
  by_cases h : u ≤ m+1+t*(2*m)
  · by_cases h' : m=1 ∧ t*(2*m)=k*(2*m) ∧ 2 ≤ k*(2*m)
    · refine ⟨N,1,by omega,cn,by omega,?_⟩
      split <;> omega
    have step : k*(2*m)=0 ∨ 2 ≤ k*(2*m) := by
      rw [← mul_assoc, mul_comm k, mul_assoc]
      omega
    refine ⟨N,u-t*(2*m)-1,by omega,cn,by omega,?_⟩
    split <;> omega
  by_cases hs : t*(2*m)=k*(2*m)
  · refine ⟨Y,u-(m-1+t*(2*m)),by omega,cy,?_,?_⟩
    · have : 3 ≤ m := by omega
      omega
    · split <;> omega
  refine ⟨Y,u-(m+t*(2*m)),by omega,cy,by omega,?_⟩
  split <;> omega

theorem achieve (a : ℕ) (ha : m=2^a) (hn : n+1=m*(3+2*k)) (hr : m<r) (hnr : r≤n) :
    Possible n r := by
  have hm := NeZero.pos m
  have he : n = m+(m+Fintype.card (Tail m k)) := by
    rw [tail_size]
    rw [show m*(3+2*k)=3*m+k*(2*m) by ring] at hn
    omega
  obtain ⟨P,b,hb,hp,h,e⟩ := select_slots (m:=m) (k:=k) (r-m) (by omega) (by omega)
  obtain ⟨S,hs⟩ := core_exists a b ha hb P h
  let A := frame (encode (core m S P))
  have eq : Fintype.card (Fin n) = Fintype.card (Idx m k) := by
    simpa [Idx,Low] using he
  let f := Fintype.equivOfCardEq eq
  refine ⟨A.submatrix f f,fun i j => sign_frame (core_binary _ _) (f i) (f j),
    (relabel f A).trans (zero_perm S P hp),?_⟩
  rw [rank_submatrix,show A = _ from rfl,frame_rank,hs,← e]
  omega
