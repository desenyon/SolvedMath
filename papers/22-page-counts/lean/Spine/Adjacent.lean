module
public import Spine.Cap
public import Mathlib.Algebra.Ring.Defs

@[expose] public section
namespace Spine
variable {d n x w : ℕ}

theorem prev_spec (hd : 0 < d) (n : ℕ) :
    face (d+1) n = face (d+1) (n+1) ∨
    ∃ r, face (d+1) n = box d r ∧ face (d+1) (n+1) = box d r + face d r ∧
      box (d+1) (n+1) = (start (d+1) (n+1) + 1) * box d r ∧
      cost (d+1) (n+1) = box d r + (start (d+1) (n+1) + 1) * prof d (box d r) := by
  have h := Nat.succ_pos d
  have hi := Nat.mod_lt n h
  have ha := start_pos (d+1) n
  have he := idx_eq (d+1) n
  generalize start (d+1) n = a at ha he
  generalize n%(d+1) = i at he hi
  rw [← he,show idx (d+1) a i + 1 = idx (d+1) a (i+1) by simp [idx,add_assoc]]
  by_cases hh : i < d
  · right
    refine ⟨idx d a i, ?_⟩
    have hh' : i+1 < d+1 := by omega
    rw [face_eq ha hi,face_eq ha hh',prof_closed hd,← box_succ hd,
      show idx d a i + 1 = idx d a (i+1) by simp [idx,add_assoc],
      box_full ha hd hh,box_eq ha hh, cost_eq ha hh,box_eq ha hh',cost_eq ha hh',
      idx_start ha hh',Nat.add_sub_cancel,Nat.add_sub_add_right,vol_l a (d-i) i,area_l]
    simp [vol_l]
  · left
    have e : i=d := by omega
    subst i
    rw [show idx (d+1) a (d+1) = idx (d+1) (a+1) 0 by
          simp only [idx,Nat.add_sub_cancel,Nat.add_zero]
          exact (Nat.mul_succ _ (a-1)).symm.trans (by congr 1; omega),face_eq ha hi,
          face_eq (by omega) h]
    simp [vol]

theorem peel (hd : 0 < d) (hw : w < face (d+1) n)
    (hx : x ≤ w ∨ (0 < n ∧ x ≤ face (d+1) (n-1))) :
    prof (d+1) (box (d+1) n + w) ≤
      prof (d+1) (box (d+1) n + w - x) + prof d x := by
  rw [prof_step hw.le]
  by_cases h : x ≤ w
  · rw [Nat.add_sub_assoc h,prof_step (show w-x ≤ face (d+1) n by omega)]
    have g := prof_sub hd (w-x) x
    rw [Nat.sub_add_cancel h] at g
    omega
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at hx
    have hp : 0 < d+1 := by omega
    obtain ⟨r,hr,_,_⟩ := face_closed hd n
    have hh := transfer d r (face (d+1) n+w-x) x (by omega) (by omega)
    rw [← hr, Nat.sub_add_cancel (by omega),min_eq_right (by omega),
        Nat.add_sub_cancel_left,prof_face] at hh
    rw [box_succ hp,cost_succ hp,add_assoc (box _ _) _ w,Nat.add_sub_assoc (by omega),
        prof_step (show face (d+1) n+w-x ≤ face (d+1) n by omega)]
    omega

theorem packed_cost (hd : 0 < d) (ih : Layers d) {t : List ℕ} {M : ℕ}
    (hl : box d n ≤ M) (hu : M ≤ box d n + face d n)
    (ht : ∀ x ∈ t, box d n ≤ x ∧ x ≤ M) :
    box d n + t.length * prof d (box d n) + prof d (t.sum - t.length * box d n) ≤
      M + (t.map (prof d)).sum := by
  have h := ih (t.map (fun x => x-box d n)) (M-box d n) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le_sub_right (ht y hy).2 _)
  have he : cap (box d n) t = List.replicate t.length (box d n) := by
    clear h
    induction t with
    | nil => rfl
    | cons x t recu =>
      have a := ht x (by simp)
      simp only [cap,List.map_cons,List.length_cons,List.replicate_succ,min_eq_left a.1]
      exact congrArg _ (recu (fun y hy => ht y (by simp [hy])))
  have hc := cap_cost hd t (n:=n) fun x hx => (ht _ hx).2.trans hu
  have hs := cap_sum (box d n) t
  rw [he,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hc
  rw [he,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hs
  rw [← hs,Nat.add_sub_cancel_left]
  unfold tailSum
  omega
