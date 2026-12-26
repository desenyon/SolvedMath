module
public import Spine.Rate

@[expose] public section
namespace Spine
variable {d k x y t h : ℕ}

theorem gain_end (hk : 2 ≤ k) (hh : h ≤ k^d) :
    gain (d+1) (k^(d+1)-h) = gain (d+1) (k^(d+1)) - gain d (k^d) + gain d (k^d-h) := by
  have hp : 0 < d+1 := by omega
  let n := idx (d+1) (k-1) d
  have hf : face (d+1) n = k^d := by
    unfold n; rw [face_eq (by omega) (Nat.lt_succ_self _)]
    simp [vol,Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have he : k^(d+1) = box (d+1) n + k^d := by
    unfold n; rw [box_eq (by omega) (Nat.lt_succ_self _)]
    simp only [vol,show d.succ - d = 1 by omega,Nat.sub_add_cancel (show 1 ≤ k by omega),
      pow_one]
    rw [pow_succ',← Nat.succ_mul]; congr 1; omega
  unfold gain
  rw [he, Nat.add_sub_assoc hh,prof_step (show k^d-h ≤ face (d+1) n by omega),prof_step hf.ge]
  omega

theorem gain_near (hd : 2 ≤ d) (ht : t ≤ (d+1)^(d-1)) :
    ((d:ℤ)+1) * gain d ((d+1)^d-t) ≤ ((d+1)^d : ℕ) - 2*(t:ℤ) := by
  have hp : 0 < d := by omega
  have h' := gain_end (d:=d-1) (k:=d+1) (by omega) ht
  rw [Nat.sub_add_cancel hp] at h'
  let z := (d+1)^(d-1)
  have hr := cube_rate (show 0 < d-1 by omega) (show 0 < d+1 by omega)
    (show z-t ≤ (d+1)^(d-1) from Nat.sub_le _ _)
  have he : (d+1)^d = (d+1)*z := by
    unfold z; rw [← pow_succ',Nat.sub_add_cancel hp]
  have hg : prof (d-1) z * (d+1) = (d-1)*z := by
    unfold z
    rw [cube_prof (by omega) (by omega),mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
  change (d-1)*(z-t) ≤ _ at hr
  change t ≤ z at ht
  rw [h']
  unfold gain
  rw [cube_prof hp (Nat.succ_pos d)]
  change ((d:ℤ)+1) * (((↑((d+1)^d:ℕ) : ℤ) - ↑(d*z)) -
    ((z:ℤ) - ↑(prof (d-1) z)) + (↑(z-t:ℕ) - ↑(prof (d-1) (z-t)))) ≤ _
  zify [ht, show 1 ≤ d by omega] at hr hg he ⊢
  linarith only [hr,hg,he,congrArg (fun r : ℤ => ((d:ℤ)+1)*r) he]

theorem last_face (hd : 2 ≤ d) :
    ∃ n, box d n = (d+1)^d - (d+1)^(d-1) := by
  refine ⟨idx d d (d-1),?_⟩
  rw [box_eq (by omega) (by omega),show d-(d-1)=1 by omega,vol,pow_one]
  have he : (d+1)^d = (d+1)*(d+1)^(d-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [he,Nat.succ_mul,Nat.add_sub_cancel]

theorem gain_pre (hd : 2 ≤ d) (hx : x ≤ (d+1)^d)
    (h : (d+1)^d ≤ x + (d+1)^(d-1)) :
    ((d:ℤ)+1) * gain d x ≤ (2:ℤ)*x - ↑((d+1)^d:ℕ) := by
  have g := gain_near hd (t:=(d+1)^d-x) (by omega)
  rw [Nat.sub_sub_self hx] at g
  omega

theorem cut_gain (hk : 2 ≤ k) (hh : h ≤ k^(k-1)) :
    gain k (k^k-h) = gain (k-1) (k^(k-1)-h) - (k^(k-2):ℕ) := by
  have hp : 0 < k := by omega
  have g := gain_end (d:=k-1) hk hh
  rw [Nat.sub_add_cancel hp,gain_base _ hp] at g
  rw [g,sub_add_eq_add_sub,zero_add]
  have he : k^(k-1) = k*k^(k-2) := by rw [← pow_succ',show k-2+1 = k-1 by omega]
  congr 1
  unfold gain
  rw [cube_prof (by omega) hp,Nat.sub_sub]
  zify [hp] at he ⊢
  linarith
