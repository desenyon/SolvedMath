module
public import Spine.Boxes

@[expose] public section
namespace Spine
variable {d n m a i : ℕ}

def locate (d m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | r+1, i => if box d (i+1) ≤ m then locate d m r (i+1) else i

def level (d m : ℕ) := locate d m m 0

theorem locate_spec (r i : ℕ) (hl : box d i ≤ m)
    (hu : m < box d (i+r+1)) :
    box d (locate d m r i) ≤ m ∧ m < box d (locate d m r i + 1) := by
  induction r generalizing i with
  | zero => exact ⟨hl,hu⟩
  | succ r ih =>
    rw [locate]
    split
    · next h => exact ih _ h (by rwa [show i+1+r+1=i+(r+1)+1 by omega])
    · next h => exact ⟨hl,by omega⟩

theorem level_spec (hd : 0 < d) (hm : 0 < m) :
    box d (level d m) ≤ m ∧ m < box d (level d m+1) := by
  apply locate_spec
  · rwa [box_zero]
  · have : 0+m+1 ≤ box d (0+m+1) := (box_mono hd).id_le (0+m+1)
    omega

theorem level_of (hd : 0 < d) (hl : box d n ≤ m) (hu : m < box d (n+1)) :
    level d m = n := by
  obtain ⟨h,g⟩ := level_spec hd ((box_pos ..).trans_le hl)
  have := (box_mono hd).lt_iff_lt.mp (hl.trans_lt g)
  have := (box_mono hd).lt_iff_lt.mp (h.trans_lt hu)
  omega

def prof : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => if m = 0 then 0 else
      cost (d+1) (level (d+1) m) + prof d (m - box (d+1) (level (d+1) m))

@[simp] theorem prof_zero (d : ℕ) : prof d 0 = 0 := by cases d <;> simp [prof]

theorem prof_closed (hd : 0 < d) (n : ℕ) : prof d (box d n) = cost d n := by
  cases d with
  | zero => omega
  | succ d =>
    have h := level_of hd (le_refl (box (d+1) n)) (box_mono hd (Nat.lt_succ_self n))
    rw [prof, ite_eq_right (box_pos ..).ne',h,Nat.sub_self,prof_zero,Nat.add_zero]

theorem prof_one (d : ℕ) : prof d 1 = d := by
  cases d with
  | zero => rfl
  | succ d => simpa only [box_zero,cost_zero] using prof_closed (Nat.succ_pos d) 0

theorem face_closed (hd : 0 < d) (n : ℕ) :
    ∃ r, face (d+1) n = box d r ∧ side (d+1) n = cost d r ∧
      start (d+1) n ≤ start d r := by
  let a := start (d+1) n
  let i := n%(d+1)
  have hi : i ≤ d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have ha : 0 < a := start_pos ..
  refine ⟨idx d a i, ?_, ?_, ?_⟩
  · rw [box_full ha hd hi]; rfl
  · rw [cost_full ha hd hi]; rfl
  · change a ≤ _
    exact (idx_start ha hd).symm.le.trans (start_mono d (by simp [idx]))

theorem prof_face (d n : ℕ) : prof d (face (d+1) n) = side (d+1) n := by
  by_cases hd : 0 < d
  · obtain ⟨r,h,g,_⟩ := face_closed hd n
    rw [h,g,prof_closed hd]
  · have : d=0 := by omega
    subst d
    simp [side,area,prof,Nat.mod_one]

theorem prof_step (h : m ≤ face (d+1) n) :
    prof (d+1) (box (d+1) n + m) = cost (d+1) n + prof d m := by
  have hd := Nat.succ_pos d
  rcases h.eq_or_lt with e|e
  · rw [e, ← box_succ hd, prof_closed hd, cost_succ hd,prof_face]
  · have hl := level_of hd (Nat.le_add_right (box (d+1) n) m)
      (by rw [box_succ hd]; exact Nat.add_lt_add_left e _)
    rw [prof, ite_eq_right (by have := box_pos (d+1) n; omega),hl,Nat.add_sub_cancel_left]

theorem prof_dim_one (hm : 0 < m) : prof 1 m = 1 := by
  have := prof_closed (show 0 < 1 by decide) (m-1)
  simpa [box,cost,vol,area,start,Nat.mod_one,Nat.sub_add_cancel hm] using this

theorem prof_box_sum (d n : ℕ) :
    prof (d+1) (box (d+1) n) =
    face (d+1) n + start (d+1) n * prof d (face (d+1) n) := by
  rw [prof_closed (Nat.succ_pos _),cost_split (Nat.succ_pos _),prof_face]
