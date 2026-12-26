module
public import Spine.Exchange
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace Spine
variable {d n M B : ℕ}

def Layers (d : ℕ) : Prop := ∀ (t : List ℕ) (M : ℕ), (∀ x ∈ t, x ≤ M) →
  prof d t.sum ≤ M + (t.map (prof (d-1))).sum

def cap (B : ℕ) (t : List ℕ) := t.map (min B)
def tailSum (B : ℕ) (t : List ℕ) := (t.map (fun x => x-B)).sum

theorem cap_sum (B : ℕ) (t : List ℕ) : (cap B t).sum + tailSum B t = t.sum := by
  induction t with
  | nil => simp [cap,tailSum]
  | cons x t ih =>
    simp only [cap,tailSum,List.map_cons,List.sum_cons] at *
    omega

theorem cap_cost (hd : 0 < d) (t : List ℕ)
    (hM : ∀ x ∈ t, x ≤ box d n + face d n) :
    ((cap (box d n) t).map (prof d)).sum +
    ((t.map (fun x => x-box d n)).map (prof (d-1))).sum = (t.map (prof d)).sum := by
  induction t with
  | nil => simp [cap]
  | cons x t ih =>
    have h := hM x (by simp)
    specialize ih fun y hy => hM _ (by simp [hy])
    have hx : prof d (min (box d n) x) + prof (d-1) (x-box d n) = prof d x := by
      rcases le_total x (box d n) with g|g
      · rw [min_eq_right g,Nat.sub_eq_zero_of_le g,prof_zero,add_zero]
      · cases d with
        | zero => omega
        | succ d =>
          rw [min_eq_left g,prof_closed hd,Nat.add_sub_cancel,
            ← prof_step (show x-box (d+1) n ≤ face (d+1) n by omega),Nat.add_sub_of_le g]
    simp only [cap,List.map_cons,List.sum_cons] at *
    omega

theorem cap_apply (hd : 0 < d) (ih : Layers d) {t : List ℕ}
    (hM : ∀ x ∈ t, x ≤ M) (hB : box d n < M) (hu : M ≤ box d n + face d n)
    (hs : tailSum (box d n) t ≤ box d n)
    (step : ∀ (u : List ℕ) (N : ℕ), u.sum = t.sum → N < M → (∀ x ∈ u, x ≤ N) →
       prof (d+1) u.sum ≤ N + (u.map (prof d)).sum) :
    prof (d+1) t.sum ≤ M + (t.map (prof d)).sum := by
  let B := box d n
  let s := tailSum B t
  have hc := cap_cost hd t (n:=n) fun x hx => (hM _ hx).trans hu
  have h := ih (t.map (fun x => x-B)) (M-B) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le_sub_right (hM y hy) B)
  change prof d s ≤ M-B + _ at h
  have he : (s :: cap B t).sum = t.sum := by
    rw [List.sum_cons,add_comm]; exact cap_sum B t
  have g := step _ B he hB (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hs
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact min_le_left ..)
  rw [he,List.map_cons,List.sum_cons] at g
  unfold B at *
  omega

theorem heavy_count (t : List ℕ) (B : ℕ) :
    (t.filter (fun x => B < x)).length * B ≤ t.sum := by
  induction t with
  | nil => simp
  | cons x t ih =>
    rw [List.filter_cons,List.sum_cons]
    split
    · rw [List.length_cons,Nat.succ_mul]; simp_all only [decide_eq_true_eq]; omega
    · omega

theorem tail_le (t : List ℕ) (B L : ℕ) (h : ∀ x ∈ t, x ≤ B+L) :
    tailSum B t ≤ (t.filter (fun x => B < x)).length * L := by
  induction t with
  | nil => simp [tailSum]
  | cons x t ih =>
    have hx := h x (by simp)
    specialize ih fun y hy => h y (by simp [hy])
    simp only [tailSum,List.map_cons,List.sum_cons] at *
    rw [List.filter_cons]
    split
    · rw [List.length_cons,Nat.succ_mul]; omega
    · simp at *; omega

theorem big_layer (hd : 0 < d) {t : List ℕ}
    (hM : ∀ x ∈ t, x ≤ M)
    (hm : t.sum < box (d+1) n + face (d+1) n)
    (hb : face (d+1) n < M) :
    ∃ r, box d r < M ∧ M ≤ box d r + face d r ∧
      tailSum (box d r) t ≤ box d r := by
  obtain ⟨s,hf,_,hs⟩ := face_closed hd n
  have hpos := face_pos (d+1) n
  obtain ⟨h,g⟩ := level_spec hd (show 0 < M-1 by omega)
  generalize level d (M-1) = r at h g
  rw [box_succ hd] at g
  refine ⟨r, by omega, by omega, ?_⟩
  have hsr : s ≤ r := Nat.le_of_lt_succ ((box_mono hd).lt_iff_lt.mp
    (by rw [box_succ hd]; omega : box d s < box d (r+1)))
  have hfr : face (d+1) n ≤ box d r := hf.le.trans ((box_mono hd).monotone hsr)
  have hh : (t.filter (fun x => box d r < x)).length ≤ start (d+1) n := by
    by_contra! hn
    have hh := (Nat.mul_le_mul hn hfr).trans (heavy_count t _)
    rw [Nat.succ_mul] at hh
    rw [box_split (show 0 < d+1 by omega) n] at hm
    omega
  have hu := hh.trans (hs.trans (start_mono d hsr))
  exact (tail_le t _ (face d r) (fun x hx => (hM _ hx).trans (by omega))).trans
    ((Nat.mul_le_mul_right _ hu).trans_eq (box_split hd r).symm)
