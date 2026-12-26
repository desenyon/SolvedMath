module
public import Spine.Adjacent

@[expose] public section
namespace Spine
variable {d n M w : ℕ} {t : List ℕ}

theorem bounds (a b : ℕ) (t : List ℕ) (h : ∀ x ∈ t, a ≤ x ∧ x ≤ b) :
    t.length*a ≤ t.sum ∧ t.sum ≤ t.length*b := by
  induction t with
  | nil => simp
  | cons x t ih =>
    specialize ih fun y hy => h _ (by simp [hy])
    have := h x (by simp)
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem dense_pack (hd : 0 < d) (ih : Layers d) (ht : ∀ x ∈ t, x ≤ M)
    (hs : t.sum = box (d+1) (n+1) + w) (hb : M ≤ face (d+1) (n+1))
    (hw : w < face (d+1) (n+1))
    (hl : ∀ x ∈ t, w < x ∧ face (d+1) n < x) :
    prof (d+1) t.sum ≤ M + (t.map (prof d)).sum := by
  let F := face (d+1) (n+1)
  let a := start (d+1) (n+1)
  have hp : 0 < d+1 := by omega
  have he : box (d+1) (n+1) = a * F := box_split hp _
  have hf : 0 < F := face_pos ..
  have ha : 0 < a := start_pos ..
  have hn : t.sum = a*F+w := hs.trans (by rw [he])
  have hne : t ≠ [] := by
    intro e; rw [e,List.sum_nil] at hn; have : 0 < a*F := by positivity
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hu : ∀ x ∈ t, x ≤ F := fun x h => (ht _ h).trans hb
  have g := (bounds 0 F t (fun x h => ⟨Nat.zero_le _,hu x h⟩)).2
  have hg : a ≤ t.length := by
    by_contra! l; have := Nat.mul_lt_mul_of_pos_right l hf; omega
  rcases hg.eq_or_lt with h|h
  · rw [← h] at g
    have hw0 : w=0 := by omega
    have eq : t = List.replicate a F := by
      have hall : ∀ z ∈ t, z = F := by
        intro z hz
        have hperm := List.perm_cons_erase hz
        have e := hperm.sum_eq
        have l := hperm.length_eq
        rw [List.length_cons] at l
        rw [List.sum_cons] at e
        have hb' := (bounds 0 F (t.erase z) (fun y hy => ⟨Nat.zero_le _,hu y
          (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hy))⟩)).2
        rw [h,l,Nat.succ_mul] at hn
        have := hu _ hz
        omega
      rw [h]
      exact List.eq_replicate_iff.mpr ⟨rfl,hall⟩
    have hh := ht x hx
    rw [eq,List.mem_replicate] at hx
    have hh' : F ≤ M := by rw [← hx.2]; exact hh
    rw [hs,hw0,add_zero,prof_box_sum,eq,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    exact Nat.add_le_add_right hh' _
  obtain heq|⟨r,e1,e2,e3,e4⟩ := prev_spec hd n
  · have := hl _ hx; have := ht _ hx; omega
  have hl' : ∀ y ∈ t, box d r ≤ y ∧ y ≤ M := fun y hy => ⟨e1.ge.trans (hl y hy).2.le,ht y hy⟩
  have hlx := hl x hx
  have hh : t.length = a+1 := by
    by_contra! l
    have hperm := List.perm_cons_erase hx
    have e := hperm.sum_eq
    have hlth := hperm.length_eq
    rw [List.length_cons] at hlth
    rw [List.sum_cons] at e
    have hsz := (bounds (box d r) M (t.erase x) (fun y hy =>
      hl' _ (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hy)))).1
    have := (Nat.mul_le_mul_right (box d r) (show a+1 ≤ (t.erase x).length by omega)).trans hsz
    change box (d+1) (n+1) = (a+1)*_ at e3
    omega
  have hh' := packed_cost hd ih (hl' _ hx |>.1.trans (ht x hx)) (hb.trans_eq e2) hl'
  rw [hh,hs,e3,show start (d+1) (n+1) = a from rfl,Nat.add_sub_cancel_left] at hh'
  rw [hs,prof_step hw.le,e4]
  exact hh'

theorem drop_zero (d : ℕ) (t : List ℕ) :
    (t.filter (fun x => x ≠ 0)).sum = t.sum ∧
    ((t.filter (fun x => x ≠ 0)).map (prof d)).sum = (t.map (prof d)).sum := by
  induction t with
  | nil => simp
  | cons x t ih =>
    rw [List.filter_cons]; split
    · simp only [List.sum_cons,List.map_cons,ih,true_and]
    · next hx => have : x=0 := by simpa using hx
                 simp only [this,List.sum_cons,List.map_cons,prof_zero,zero_add,ih,and_self]

theorem layers_step (hd : 0 < d) (ih : Layers d) (m M : ℕ) (t : List ℕ)
    (hm : t.sum = m) (ht : ∀ x ∈ t, x ≤ M) (hz : ∀ x ∈ t, 0 < x) :
    prof (d+1) m ≤ M + (t.map (prof d)).sum := by
  have hp : 0 < d+1 := by omega
  by_cases hzero : m=0
  · simp [hzero]
  have hne : t ≠ [] := by intro he; simp [he] at hm; omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  by_cases hone : m=1
  · have h := List.le_sum_of_mem hx
    have g := List.le_sum_of_mem (List.mem_map_of_mem (f:=prof d) hx)
    have he : x=1 := by have := hz _ hx; omega
    have := ht _ hx
    rw [he,prof_one] at g
    rw [hone,prof_one]
    omega
  obtain ⟨hl,hu⟩ := level_spec hp (show 0 < m by omega)
  generalize level (d+1) m = n at hl hu
  rw [box_succ hp] at hu
  by_cases hbig : face (d+1) n < M
  · obtain ⟨r,h1,h2,h3⟩ := big_layer hd ht (hm.trans_lt hu) hbig
    rw [← hm]
    apply cap_apply hd ih ht h1 h2 h3
    intro u N he hn hN
    obtain ⟨q,g⟩ := drop_zero d u
    rw [← g,he,hm]
    exact layers_step hd ih m N _ (q.trans (he.trans hm))
      (fun z h => hN _ (List.mem_filter.mp h).1) (by
        intro z h
        have := of_decide_eq_true (List.mem_filter.mp h).2
        omega)
  let v := m-box (d+1) n
  have he : m = box (d+1) n + v := by unfold v; omega
  have hw : v < face (d+1) n := by omega
  by_cases hsmall : ∃ z ∈ t, z ≤ v ∨ (0 < n ∧ z ≤ face (d+1) (n-1))
  · obtain ⟨z,hz',hc⟩ := hsmall
    have hperm := List.perm_cons_erase hz'
    have s := hperm.sum_eq
    rw [List.sum_cons] at s
    have hmap := (hperm.map (prof d)).sum_eq
    rw [List.map_cons,List.sum_cons] at hmap
    have hmem : ∀ y ∈ t.erase z, y ∈ t := fun y hy =>
      hperm.mem_iff.mpr (List.mem_cons_of_mem _ hy)
    have hlt : m-z < m := by have := hz _ hz'; omega
    have hh := layers_step hd ih (m-z) M (t.erase z) (by omega)
      (fun y hy => ht _ (hmem _ hy)) (fun y hy => hz _ (hmem _ hy))
    have hp' := peel hd hw hc
    rw [← he] at hp'
    omega
  cases n with
  | zero =>
    rw [box_zero] at hl hu
    have : face (d+1) 0 = 1 := by simp [face,vol,start]
    omega
  | succ n =>
    rw [← hm]
    apply dense_pack hd ih ht (hm.trans he) (le_of_not_gt hbig) hw
    intro z hz'
    have hh : ¬(z ≤ v ∨ (0 < n+1 ∧ z ≤ face (d+1) n)) :=
      fun h => hsmall ⟨z,hz',by simpa using h⟩
    omega
termination_by (m,M)

theorem layers (d : ℕ) (hd : 0 < d) : Layers d := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro t M ht
    rw [Nat.add_sub_cancel]
    by_cases h : 0 < d
    · obtain ⟨q,g⟩ := drop_zero d t
      rw [← g]
      exact layers_step h (ih h) _ _ _ q
        (fun z hz => ht _ (List.mem_filter.mp hz).1) (by
          intro z hz
          have := of_decide_eq_true (List.mem_filter.mp hz).2
          omega)
    · have : d=0 := by omega
      subst d
      by_cases hz : t.sum=0
      · simp [hz]
      have : M ≠ 0 := by
        intro e
        have := (bounds 0 M t (fun z h => ⟨Nat.zero_le _,ht _ h⟩)).2
        simp [e] at this
        contradiction
      rw [prof_dim_one (by omega : 0 < t.sum)]
      omega
