module
public import Range.Encode
public import Range.Values
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace SignRange
open Finset

theorem count {k h d b : ℕ} (hk : k=d+1) (hd : 0<d)
    (hh : 40*b+20≤h) (hw : 4*2^k+2≤h)
    (hs : (∑ i : Fin k, 2^i.val)*2^d≤h-4*b) :
    2^(k*b) ≤ #(values (k+h))^2 := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨T,hT⟩ := response hk hd (by omega : 4*b≤h) hs
  let V := values (k+h)
  have h1 (f : Word k b) : ∃ v : (↥V × ↥V),
      ((v.1.val-v.2.val-score h (4*b) (encode f)*factor d:ℤ):Space k h)*volume (Idx k h)=T := by
    obtain ⟨p,hp,q,hq,e⟩ := hT (encode f)
    exact ⟨(⟨p,hp⟩,⟨q,hq⟩),e⟩
  choose F hf using h1
  have hi : Function.Injective F := by
    intro f g e
    have h2 := hf f
    rw [e] at h2
    have h3 := volume_inj (h2.trans (hf g).symm)
    have h4 := mul_right_cancel₀ (factor_ne d) (sub_right_inj.mp h3)
    exact score_inj (h:=h) (L:=4*b) (by omega) hw le_rfl h4
  have e := Fintype.card_le_of_injective F hi
  simpa only [Word,Digit,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_prod,Fintype.card_coe,pow_mul,sq,V] using e

theorem cost (k : ℕ) : (∑ i : Fin k, 2^i.val)+1=2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    omega

theorem lower (n : ℕ) (hn : 4096≤n) : n^n≤#(values n)^256 := by
  let d := (Nat.log 2 n-3)/2
  let k := d+1
  let h := n-k
  let b := n/44
  have h0 : 12 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hd : 4 ≤ d := by unfold d; omega
  have he : 8*(2^d)^2 ≤ n := by
    have h1 := Nat.pow_le_pow_right (by decide : 0<2)
      (show 3+d*2≤Nat.log 2 n by unfold d;omega)
    rw [pow_add,pow_mul] at h1
    exact h1.trans (Nat.pow_log_le_self _ (by omega))
  have hN : n ≤ 2^(2*k+3) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold k d;omega))
  have hp : 16≤2^d := Nat.pow_le_pow_right (by decide : 0<2) hd
  have hq : 128*2^d ≤ n := by nlinarith
  have hc : k ≤ 2^d := Nat.lt_two_pow_self
  have ht : k+h=n := by unfold h;omega
  have hs := cost k
  have hu : 2^k=2^d*2 := pow_succ 2 d
  have hv : (∑ i : Fin k, 2^i.val)*2^d≤h-4*b := by
    have h1 : (∑ i : Fin k, 2^i.val)*2^d≤2^k*2^d := Nat.mul_le_mul_right _ (by omega)
    rw [hu] at h1
    have h2 : 4*(∑ i : Fin k, 2^i.val)*2^d≤n := by nlinarith
    unfold b
    rw [mul_assoc] at h2
    omega
  have hcount := count (show k=d+1 from rfl) (by omega) (by unfold b; omega) (by omega) hv
  rw [ht] at hcount
  calc
    _ ≤ (2^(2*k+3))^n := Nat.pow_le_pow_left hN _
    _ ≤ (2^(k*b))^128 := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have he1 : n≤48*b := by unfold b; omega
      have he2 : (2*k+3)*48≤k*128 := by unfold k;omega
      calc
        _ ≤ (2*k+3)*(48*b) := by gcongr
        _ = (2*k+3)*48*b := by ring
        _ ≤ k*128*b := Nat.mul_le_mul_right _ he2
        _ = _ := by ring
    _ ≤ _ := by simpa only [← pow_mul] using Nat.pow_le_pow_left hcount 128

end SignRange
