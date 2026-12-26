module
public import Spine.Holes

@[expose] public section
namespace Spine
variable {d i u : ℕ}

theorem scale_area (a j i : ℕ) : a*(a+1)*area a j i =
    (j*(a+1)+i*a)*vol a j i := by
  cases j <;> cases i <;>
    simp only [area,vol,Nat.add_sub_cancel,pow_succ a,pow_succ (a+1)] <;> ring

theorem slope (hd : 6 ≤ d) (hi : i < d) (hu : u ≤ face d (idx d d i)) :
    6*((d:ℤ)+1)*gain (d-1) u ≤ (7+(i:ℤ))*u := by
  have hpos : 0 < d-1 := by omega
  let j := d-1-i
  have hj : j+i+1 = d := by unfold j; omega
  rw [face_eq (by omega) hi] at hu
  obtain ⟨n,hv,hc⟩ : ∃ n, box (d-1) n = vol d j i ∧ cost (d-1) n = area d j i :=
    ⟨idx (d-1) d i,box_full (by omega) hpos (by omega),cost_full (by omega) hpos (by omega)⟩
  have r := rate hpos (hu.trans_eq hv.symm)
  rw [hc,hv] at r
  have g := Nat.mul_le_mul_left (d*(d+1)) r
  rw [mul_left_comm,scale_area] at g
  have hh : u*(j*(d+1)+i*d) ≤ d*(d+1)*prof (d-1) u := by
    apply le_of_mul_le_mul_right _ (vol_pos (show 0 < d by omega) (j:=j) (i:=i))
    convert g using 1 <;> ring
  have hz : j*(d+1)+i*d+1+i=d*d := by
    nlinarith [congrArg (fun r => r*(d+1)) hj]
  unfold gain
  zify at hh hz hd ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < d by omega)
  have hat : 0 ≤ ((d:ℤ)-6)*(1+i)*u := by
    have : (0:ℤ) ≤ (d:ℤ)-6 := by omega
    positivity
  linarith only [hat,hh,congrArg (fun r : ℤ => r*u) hz]

def tile (d i : ℕ) := box d (idx d d i)
def width (d i : ℕ) := face d (idx d d i)

theorem step_slope (hd : 6 ≤ d) (hi : i < d) (u : ℕ) :
    6*((d:ℤ)+1)*(gain d (tile d i + u) - gain d (tile d i)) ≤
    (7+(i:ℤ))*↑(min u (width d i)) +
    6*((d:ℤ)+1)*(gain d (tile d (i+1) + (u-width d i)) - gain d (tile d (i+1))) := by
  have hh : ∀ v, v ≤ width d i →
      6*((d:ℤ)+1)*(gain d (tile d i + v) - gain d (tile d i)) ≤ (7+(i:ℤ))*v := by
    intro v hv
    have h := slope hd hi hv
    cases d with
    | zero => omega
    | succ d =>
      have eq : gain (d+1) (tile (d+1) i + v) - gain (d+1) (tile (d+1) i) =
          gain d v := by
        unfold gain tile
        rw [prof_step hv, prof_closed (show 0 < d+1 by omega)]
        omega
      rw [eq]; exact h
  rcases le_total u (width d i) with h|h
  · rw [Nat.sub_eq_zero_of_le h, min_eq_left h,add_zero,sub_self,mul_zero,add_zero]
    exact hh _ h
  · have he : tile d (i+1) = tile d i + width d i := by
      unfold tile width
      rw [show idx d d (i+1) = idx d d i + 1 by simp [idx,add_assoc],box_succ (by omega)]
    have h1 := hh (width d i) le_rfl
    rw [← he] at h1
    rw [min_eq_right h,show tile d (i+1)+(u-width d i)=tile d i+u by omega]
    linarith only [h1]

theorem width_ge (hd : 6 ≤ d) (hb : (d+1)^d ≤ 3*d^d) (i : ℕ) :
    (d+1)^(d-1) ≤ 3*width d i := by
  have h := face_mono (show 0 < d by omega) (show idx d d 0 ≤ idx d d i by simp [idx])
  rw [face_eq (by omega) (by omega),vol,Nat.sub_zero,pow_zero,mul_one] at h
  have hh : (d+1)*((d+1)^(d-1)) ≤ 3*(d*d^(d-1)) := by
    rw [← pow_succ',← pow_succ',Nat.sub_add_cancel (by omega)]
    exact hb
  apply le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
  unfold width
  nlinarith

theorem near_start (hd : 6 ≤ d) (hb : (d+1)^d ≤ 3*d^d) {F : ℕ}
    (hf : F=(d+1)^(d-1)) (hu : 9*u ≤ 11*F) :
    18*((d:ℤ)+1)*gain d (d^d+u) ≤ 21*(u:ℤ) + ↑(3*u-F:ℕ) +
      ↑(3*u-2*F:ℕ) + ↑(3*u-3*F:ℕ) := by
  have w : ∀ i, F ≤ 3*width d i := fun i => hf.le.trans (width_ge hd hb i)
  let x := u-width d 0
  let y := x-width d 1
  let z := y-width d 2
  have a := step_slope hd (show 0<d by omega) u
  have b := step_slope hd (show 1<d by omega) x
  have c := step_slope hd (show 2<d by omega) y
  have e := step_slope hd (show 3<d by omega) z
  have tx : 3*x ≤ 3*u-F := by have := w 0; unfold x; omega
  have ty : 3*y ≤ 3*u-2*F := by have := w 1; unfold y; omega
  have tz : 3*z ≤ 3*u-3*F := by have := w 2; unfold z; omega
  have hx : min u (width d 0) + x = u := by unfold x; omega
  have hy : min x (width d 1) + y = x := by unfold y; omega
  have hz : min y (width d 2) + z = y := by unfold z; omega
  have hw : z ≤ width d 3 := by have := w 3; omega
  rw [min_eq_left hw,Nat.sub_eq_zero_of_le hw,add_zero,sub_self,mul_zero] at e
  rw [show tile d 0 = d^d from cube_box (by omega) (by omega),gain_base d (by omega)] at a
  change 6*((d:ℤ)+1)*_ ≤ _ + 6*((d:ℤ)+1)*(gain d (tile d 1 + x) - gain d (tile d 1)) at a
  change 6*((d:ℤ)+1)*_ ≤ _ + 6*((d:ℤ)+1)*(gain d (tile d 2 + y) - gain d (tile d 2)) at b
  change 6*((d:ℤ)+1)*_ ≤ _ + 6*((d:ℤ)+1)*(gain d (tile d 3 + z) - gain d (tile d 3)) at c
  zify at hx hy hz tx ty tz
  norm_num at a b c e
  linarith only [a,b,c,e,hx,hy,hz,tx,ty,tz]
