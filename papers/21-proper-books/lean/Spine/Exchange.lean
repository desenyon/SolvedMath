module
public import Spine.Profile

@[expose] public section
namespace Spine

def Transfer (d : ℕ) : Prop :=
  ∀ n x y : ℕ, x ≤ box d n → y ≤ box d n →
    prof d (min (x+y) (box d n)) + prof d (x+y-box d n) ≤ prof d x + prof d y

variable {d x y n : ℕ}

theorem move_one (hd : 0 < d) (ih : Transfer d) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y < box (d+1) n) :
    ∃ t, 0 < t ∧ t ≤ x ∧ y+t ≤ box (d+1) n ∧
      prof (d+1) (x-t) + prof (d+1) (y+t) ≤ prof (d+1) x + prof (d+1) y := by
  have hp : 0 < d+1 := by omega
  obtain ⟨ly,uy⟩ := level_spec hp (hx.trans_le hxy)
  generalize level (d+1) y = b at ly uy
  have hbn := (box_mono hp).lt_iff_lt.mp (ly.trans_lt hy)
  have hcap : box (d+1) b + face (d+1) b ≤ box (d+1) n := by
    rw [← box_succ hp]; exact (box_mono hp).monotone hbn
  rw [box_succ hp] at uy
  by_cases hx1 : x = 1
  · subst x
    refine ⟨1,by omega,by omega,by omega,?_⟩
    let v := y - box (d+1) b
    have he : y = box (d+1) b + v := by unfold v; omega
    have hv : v+1 ≤ face (d+1) b := by unfold v; omega
    obtain ⟨r,hf,_⟩ := face_closed hd b
    have h := ih r v 1 (by omega) (by omega)
    rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega),prof_zero,prof_one] at h
    rw [Nat.sub_self, prof_zero,prof_one,he,add_assoc,prof_step hv,prof_step (show v ≤ _ from by omega)]
    omega
  obtain ⟨lx,ux⟩ := level_spec hp (show 0 < x-1 by omega)
  generalize level (d+1) (x-1) = a at lx ux
  have hab : a ≤ b := Nat.le_of_lt_succ ((box_mono hp).lt_iff_lt.mp (by rw [box_succ hp]; omega : box (d+1) a < box (d+1) (b+1)))
  have hf := face_mono hp hab
  rw [box_succ hp] at ux
  let u := x-box (d+1) a
  let v := y-box (d+1) b
  let w := face (d+1) b
  have hu : 0 < u ∧ u ≤ face (d+1) a := by unfold u; omega
  have hv : v < w := by unfold v w; omega
  have he : x = box (d+1) a + u := by unfold u; omega
  have hg : y = box (d+1) b + v := by unfold v; omega
  let t := min u (w-v)
  have ht : 0 < t ∧ t ≤ u ∧ v+t ≤ w := by unfold t; omega
  change face (d+1) a ≤ w at hf
  change box (d+1) b + w ≤ _ at hcap
  refine ⟨t,ht.1,by omega,by omega,?_⟩
  obtain ⟨r,hr,_⟩ := face_closed hd b
  change w = box d r at hr
  have hs := ih r u v (by omega) (by omega)
  rw [← hr,show min (u+v) w = v+t by unfold t; omega,
      show u+v-w = u-t by unfold t; omega] at hs
  rw [show x-t = box (d+1) a + (u-t) by omega,
      show y+t = box (d+1) b + (v+t) by omega,
      he,hg,prof_step (show u-t ≤ face (d+1) a by omega),prof_step ht.2.2,
      prof_step hu.2,prof_step hv.le]
  omega

theorem transfer (d : ℕ) : Transfer d := by
  induction d with
  | zero => intro n x y _ _; simp [prof]
  | succ d ih =>
    by_cases hd : 0 < d
    · intro n x y hx hy
      suffices h : ∀ a b : ℕ, a ≤ b → b ≤ box (d+1) n →
          prof (d+1) (min (a+b) (box (d+1) n)) + prof (d+1) (a+b-box (d+1) n)
            ≤ prof (d+1) a + prof (d+1) b by
        rcases le_total x y with hxy|hyx
        · exact h _ _ hxy hy
        · rw [add_comm x y,add_comm (prof _ x)]
          exact h _ _ hyx hx
      intro a
      induction a using Nat.strong_induction_on with
      | h a recu =>
        intro b hab hb
        by_cases ha : a = 0
        · subst a; simp [min_eq_left hb,Nat.sub_eq_zero_of_le hb]
        by_cases he : b = box (d+1) n
        · rw [he,min_eq_right (by omega),Nat.add_sub_cancel,add_comm]
        obtain ⟨t,ht,h1,h2,h3⟩ := move_one hd ih (by omega) hab (lt_of_le_of_ne hb he)
        have h := (recu (a-t) (by omega) (b+t) (by omega) h2).trans h3
        rwa [show a-t+(b+t)=a+b by omega] at h
    · have : d = 0 := by omega
      subst d
      intro n x y hx hy
      by_cases h : x = 0
      · subst x; simp [min_eq_left hy,Nat.sub_eq_zero_of_le hy]
      by_cases g : y = 0
      · subst y; simp [min_eq_left hx,Nat.sub_eq_zero_of_le hx]
      have b : ∀ z, prof 1 z ≤ 1 := by
        intro z; by_cases hz : z=0
        · simp [hz]
        · exact (prof_dim_one (by omega : 0 < z)).le
      rw [prof_dim_one (by omega : 0 < x),prof_dim_one (by omega : 0 < y)]
      exact Nat.add_le_add (b _) (b _)

theorem prof_sub (hd : 0 < d) (x y : ℕ) : prof d (x+y) ≤ prof d x + prof d y := by
  have h : x+y ≤ box d (x+y) := (box_mono hd).id_le _
  have g := transfer d (x+y) x y (by omega) (by omega)
  rwa [min_eq_left h,Nat.sub_eq_zero_of_le h,prof_zero,add_zero] at g
