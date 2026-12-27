module
public import C.Row
@[expose] public section
namespace Chir
open Finset

theorem sumBits {M : Type} [AddCommMonoid M] (r : ℕ) (f : Bits (r+1) → M) :
    ∑ u, f u = (∑ u : Bits r, f (Fin.cons false u)) + ∑ u : Bits r, f (Fin.cons true u) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Bool)) f,Fintype.sum_prod_type,
      Fintype.sum_bool,add_comm]
  rfl

theorem prodBits {M : Type} [CommMonoid M] (r : ℕ) (f : Bits (r+1) → M) :
    ∏ u, f u = (∏ u : Bits r, f (Fin.cons false u)) * ∏ u : Bits r, f (Fin.cons true u) := by
  rw [←Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (r+1) => Bool)) f,Fintype.prod_prod_type,
      Fintype.prod_bool,mul_comm]
  rfl

variable {r : ℕ}
theorem residue_box (f : Bits r → ℕ) :
    box r f ≡ ∑ u, f u [MOD base - 1] := by
  induction r with
  | zero =>
    rw [box,Fintype.sum_unique]
    exact congrArg (fun u => f u % (base-1)) (Subsingleton.elim _ _)
  | succ r ih =>
    rw [box,sumBits]
    apply (ih _).add
    have e : base ≡ 1 [MOD base - 1] := by
      symm
      rw [Nat.modEq_iff_dvd' (by decide : 1 ≤ base)]
    have t : 2 ^ span r ≡ 1 [MOD base - 1] := by
      simpa only [base,span,pow_mul,one_pow] using e.pow (2^r)
    exact (t.mul (ih _)).trans (by rw [one_mul])

theorem sum_box (hr : r ≤ 18) (f : Bits r → ℕ) (hf : ∀ u, f u < bound) :
    box r f % (base-1) = ∑ u, f u := by
  have b := sum_le_card_nsmul (univ : Finset (Bits r)) f bound (fun i _ => (hf i).le)
  simp only [card_univ,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,smul_eq_mul] at b
  have t := le_trans b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
  exact Eq.trans (residue_box f) (Nat.mod_eq_of_lt (lt_of_le_of_lt t (by decide)))

def code (x : ℤ) := (x : Resid).val

theorem code_lt (x : ℤ) : code x < bound := ZMod.val_lt _

theorem cast_code (x : ℤ) : (code x : Resid) = x := ZMod.natCast_zmod_val _

theorem boot (r : ℕ) :
    start r 1 (bound-1) = box r (fun u => code (parity r u)) := by
  rw [start_box]
  apply congrArg (box r)
  funext u
  rcases parity_cases u with h|h <;> rw [h] <;> decide

theorem hop_code (a : Fin r → ℤ) (c : ℤ) (h : normrow a c ≤ 64) (f : Bits r → ℤ) :
    hop a c (box r (fun u => code (f u))) = box r (fun u => code (f u * row a c u)) := by
  rw [hop_box a c h (fun _ => code_lt _)]
  apply congrArg (box r)
  funext u
  have e := lane_val a c h u (code_lt (f u))
  rw [cast_code,←Int.cast_mul] at e
  have z := congrArg ZMod.val e
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by exact Nat.mod_lt _ cap_pos : lane a c u (code (f u)) < bound)] at z
  exact z

def steps : (m : ℕ) → (Fin m → Fin r → ℤ) → (Fin m → ℤ) → ℕ
| 0,_,_ => start r 1 (bound-1)
| m+1,a,c => hop (a 0) (c 0) (steps m (fun i => a i.succ) (fun i => c i.succ))

def tab {m : ℕ} (a : Fin m → Fin r → ℤ) (c : Fin m → ℤ) :=
  steps m a c % (base-1) % bound

theorem steps_box {m : ℕ} (a : Fin m → Fin r → ℤ) (c : Fin m → ℤ)
    (h : ∀ i, normrow (a i) (c i) ≤ 64) :
    steps m a c = box r (fun u => code (parity r u * ∏ i, row (a i) (c i) u)) := by
  induction m with
  | zero => simp [steps,boot]
  | succ m ih =>
    rw [steps,ih _ _ (fun i => h i.succ),hop_code _ _ (h 0)]
    apply congrArg (box r)
    funext u
    rw [Fin.prod_univ_succ,mul_assoc,mul_comm (∏ i : Fin m, _)]

theorem tab_eq {m : ℕ} (hr : r ≤ 18) (a : Fin m → Fin r → ℤ) (c : Fin m → ℤ)
    (h : ∀ i, normrow (a i) (c i) ≤ 64) :
    (tab a c : Resid) = ↑(∑ u, parity r u * ∏ i, row (a i) (c i) u : ℤ) := by
  rw [tab,steps_box _ _ h,sum_box hr _ (fun _ => code_lt _),ZMod.natCast_mod]
  simp only [Nat.cast_sum,cast_code,Int.cast_sum]
end Chir
