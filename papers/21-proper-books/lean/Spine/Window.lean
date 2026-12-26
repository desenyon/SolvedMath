module
public import Spine.Slopes
public import Spine.Bounds

@[expose] public section
namespace Spine

def Window (d A : ℕ) : Prop :=
  ∀ e : ℕ, e < d^2 →
    (d+2)*A + (threshold d + e) ≤ (d+1)^d ∧
    2*A ≤ (d+1)^(d-1) ∧
    2*(A+e) ≤ threshold d ∧
    (d+1)^(d-1) + e ≤ d^d ∧
    (∀ x : ℕ, threshold d ≤ x → x ≤ threshold d + e + A →
      ((d:ℤ)+1)*gain d x ≤ 2*(A:ℤ)) ∧
    (∀ h : ℕ, A ≤ h → h ≤ (d+1)^(d-1) →
      gain d (threshold d + e + h) + gain d ((d+1)^d-h) ≤ ↑((d+1)^(d-1) : ℕ))

variable {d e F x : ℕ}

theorem near_bound (hd : 6 ≤ d) (hf : F=(d+1)^(d-1)) (he : e < d^2)
    (hl : threshold d ≤ x) (hu : x ≤ threshold d + e + F) :
    ((d:ℤ)+1)*gain d x ≤ 2*(↑(max (F/2) (x-(threshold d+e))) : ℤ) := by
  have hr := cube_ratio hd
  have ht := small_tail hd
  rw [← hf] at ht
  have heq : threshold d = d^d+threshold (d-1) := by
    cases d with
    | zero => omega
    | succ d => rw [threshold,Nat.add_sub_cancel]
  have hfp : 0 < F := hf.symm ▸ (by positivity : 0 < (d+1)^(d-1))
  have hs := near_start hd hr hf (u:=x-d^d) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at hs
  let q := ((d:ℤ)+1) * gain d x
  have ht' : 18*q ≤ 21*↑(x-d^d:ℕ) + ↑(3*(x-d^d)-F:ℕ) +
      ↑(3*(x-d^d)-2*F:ℕ) + ↑(3*(x-d^d)-3*F:ℕ) := by
    unfold q; rw [← mul_assoc]; exact hs
  change q ≤ _
  omega

theorem large_window (hd : 6 ≤ d) : Window d ((d+1)^(d-1)/2) := by
  intro e he
  let F := (d+1)^(d-1)
  have hF : (d+1)^d = (d+1)*F := by
    unfold F; rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hL : 6*F ≤ (d+1)^d := by
    rw [hF]; exact Nat.mul_le_mul_right _ (by omega)
  have hB := cube_ratio hd
  have ht := small_tail hd
  have hX := far_left hd
  have hY : d^d ≤ threshold d := by
    cases d with
    | zero => omega
    | succ d => rw [threshold]; omega
  change 9*(threshold (d-1)+d^2) ≤ 2*F at ht
  change 2*(threshold d+d^2) ≤ d*F at hX
  have he' : (d+1)^d = d*F+F := by rw [hF,Nat.succ_mul]
  change (d+2)*(F/2) + _ ≤ _ ∧ 2*(F/2) ≤ F ∧ 2*(F/2+e) ≤ _ ∧ F+e ≤ _ ∧ _
  refine ⟨?_,by omega,by omega,by omega,?_,?_⟩
  · have hh := Nat.mul_le_mul_left (d+2) (show 2*(F/2) ≤ F by omega)
    rw [mul_left_comm, Nat.add_mul d 2 F] at hh
    omega
  · intro x hl hu
    have h := near_bound hd (show F=(d+1)^(d-1) from rfl) he hl (by omega : x ≤ _)
    rw [max_eq_left (by omega)] at h
    exact h
  · intro h ha hh
    change F/2 ≤ h at ha
    change h ≤ F at hh
    have g := near_bound hd (show F=(d+1)^(d-1) from rfl) he
      (x:=threshold d + e + h) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left,max_eq_right ha] at g
    have j := gain_near (by omega : 2 ≤ d) hh
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<d+1 by omega)
    have eq : (↑((d+1)^d:ℕ) : ℤ) = ((d:ℤ)+1)*↑((d+1)^(d-1):ℕ) := by exact_mod_cast hF
    rw [mul_add,← eq]
    omega
