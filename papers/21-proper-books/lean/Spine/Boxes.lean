module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace Spine
variable {a d i j m n : ℕ}

def vol (a j i : ℕ) := a^j * (a+1)^i
def area (a j i : ℕ) :=
  j * a^(j-1) * (a+1)^i + i * a^j * (a+1)^(i-1)

theorem vol_pos (ha : 0 < a) : 0 < vol a j i := by unfold vol; positivity
theorem vol_s (a j i : ℕ) : vol a (j+1) i = a * vol a j i := by
  unfold vol; rw [pow_succ]; ring
theorem vol_l (a j i : ℕ) : vol a j (i+1) = (a+1) * vol a j i := by
  unfold vol; rw [pow_succ]; ring
theorem area_s (a j i : ℕ) : area a (j+1) i = vol a j i + a * area a j i := by
  cases j with
  | zero => simp [area,vol]; ring
  | succ j => simp only [area,vol,Nat.add_sub_cancel,pow_succ a]; ring
theorem area_l (a j i : ℕ) : area a j (i+1) = vol a j i + (a+1) * area a j i := by
  cases i with
  | zero => simp [area,vol]; ring
  | succ i => simp only [area,vol,Nat.add_sub_cancel,pow_succ (a+1)]; ring

def start (d n : ℕ) := n / d + 1
def idx (d a i : ℕ) := d * (a-1) + i
def box (d n : ℕ) := vol (start d n) (d - n%d) (n%d)
def cost (d n : ℕ) := area (start d n) (d - n%d) (n%d)
def face (d n : ℕ) := vol (start d n) (d - 1 - n%d) (n%d)
def side (d n : ℕ) := area (start d n) (d - 1 - n%d) (n%d)
theorem start_pos (d n : ℕ) : 0 < start d n := Nat.succ_pos _
theorem box_pos (d n : ℕ) : 0 < box d n := vol_pos (start_pos ..)
theorem face_pos (d n : ℕ) : 0 < face d n := vol_pos (start_pos ..)

theorem idx_start (ha : 0 < a) (hi : i < d) : start d (idx d a i) = a := by
  unfold start idx
  rw [Nat.add_comm (d * _) i, Nat.add_mul_div_left _ _ (by omega : 0 < d),Nat.div_eq_of_lt hi]
  omega
theorem idx_mod (a : ℕ) (hi : i < d) : idx d a i % d = i := by
  unfold idx
  rw [Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
theorem idx_eq (d n : ℕ) : idx d (start d n) (n%d) = n := by
  simp [idx,start,Nat.div_add_mod]

theorem box_eq (ha : 0 < a) (hi : i < d) :
    box d (idx d a i) = vol a (d-i) i := by rw [box,idx_mod a hi,idx_start ha hi]
theorem cost_eq (ha : 0 < a) (hi : i < d) :
    cost d (idx d a i) = area a (d-i) i := by rw [cost,idx_mod a hi,idx_start ha hi]
theorem face_eq (ha : 0 < a) (hi : i < d) :
    face d (idx d a i) = vol a (d-1-i) i := by rw [face,idx_mod a hi,idx_start ha hi]
theorem side_eq (ha : 0 < a) (hi : i < d) :
    side d (idx d a i) = area a (d-1-i) i := by rw [side,idx_mod a hi,idx_start ha hi]

theorem box_full (ha : 0 < a) (hd : 0 < d) (hi : i ≤ d) :
    box d (idx d a i) = vol a (d-i) i := by
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [show idx d a d = idx d (a+1) 0 by
          simp only [idx,Nat.add_sub_cancel,Nat.add_zero]
          exact (Nat.mul_succ d (a-1)).symm.trans (by congr 1; omega),
        box_eq (by omega) hd]
    simp [vol]
  · exact box_eq ha h

theorem cost_full (ha : 0 < a) (hd : 0 < d) (hi : i ≤ d) :
    cost d (idx d a i) = area a (d-i) i := by
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [show idx d a d = idx d (a+1) 0 by
          simp only [idx,Nat.add_sub_cancel,Nat.add_zero]
          exact (Nat.mul_succ d (a-1)).symm.trans (by congr 1; omega),
        cost_eq (by omega) hd]
    simp [area]
  · exact cost_eq ha h

theorem box_split (hd : 0 < d) (n : ℕ) : box d n = start d n * face d n := by
  unfold box face
  rw [show d - n%d = (d-1-n%d)+1 by have := Nat.mod_lt n hd; omega,vol_s]
theorem cost_split (hd : 0 < d) (n : ℕ) :
    cost d n = face d n + start d n * side d n := by
  unfold cost side face
  rw [show d - n%d = (d-1-n%d)+1 by have := Nat.mod_lt n hd; omega,area_s]
theorem box_succ (hd : 0 < d) (n : ℕ) :
    box d (n+1) = box d n + face d n := by
  generalize hn : start d n = a
  have ha := start_pos d n
  rw [hn] at ha
  have he := idx_eq d n
  rw [hn] at he
  have hi := Nat.mod_lt n hd
  generalize n%d = i at he hi
  rw [← he, show idx d a i + 1 = idx d a (i+1) by simp [idx,add_assoc],
    box_full ha hd hi,box_eq ha hi,face_eq ha hi,
    show d-i = d-(i+1)+1 by omega,show d-1-i = d-(i+1) by omega,vol_l,vol_s]
  ring
theorem cost_succ (hd : 0 < d) (n : ℕ) :
    cost d (n+1) = cost d n + side d n := by
  have ha := start_pos d n
  have he := idx_eq d n
  have hi := Nat.mod_lt n hd
  generalize start d n = a at ha he
  generalize n%d = i at he hi
  rw [← he, show idx d a i + 1 = idx d a (i+1) by simp [idx,add_assoc],
    cost_full ha hd hi,cost_eq ha hi,side_eq ha hi,
    show d-i = d-(i+1)+1 by omega,show d-1-i = d-(i+1) by omega,area_l,area_s]
  ring

theorem box_mono (hd : 0 < d) : StrictMono (box d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [box_succ hd]
  exact Nat.lt_add_of_pos_right (face_pos ..)

theorem start_mono (d : ℕ) : Monotone (start d) := by
  intro i j hij
  exact Nat.add_le_add_right (Nat.div_le_div_right hij) _

theorem face_mono (hd : 0 < d) : Monotone (face d) := by
  apply monotone_nat_of_le_succ
  intro n
  have hi := Nat.mod_lt n hd
  have ha := start_pos d n
  have he := idx_eq d n
  generalize start d n = a at ha he
  generalize n%d = i at he hi
  rw [← he, face_eq ha hi]
  by_cases hh : i+1 < d
  · rw [show idx d a i + 1 = idx d a (i+1) by simp [idx,add_assoc],face_eq ha hh,
      show d-1-i = d-1-(i+1)+1 by omega,vol_s,vol_l]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · rw [show idx d a i + 1 = idx d (a+1) 0 by
          simp only [idx,Nat.add_sub_cancel,Nat.add_zero,add_assoc,show i+1=d by omega]
          exact (Nat.mul_succ d (a-1)).symm.trans (by congr 1; omega),
        face_eq (by omega) hd,show d-1=i by omega]
    simp [vol]

theorem box_zero (d : ℕ) : box d 0 = 1 := by simp [box,vol,start]
theorem cost_zero (d : ℕ) : cost d 0 = d := by simp [cost,area,start]
