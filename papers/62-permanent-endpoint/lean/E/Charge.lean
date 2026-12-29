module
public import E.Sharpen

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {x l f u c r t : ℝ} {w : Fin n → ℝ} {b : Dist (Fin n)}

def charge (p : Fin n → Dist F) (A : Arr F n m) (f u : ℝ) (b : Dist (Fin n)) (r t : ℝ) :=
  pr (joint p) (fun y => Bad (add y A)) ≤
    (1-f)*r*(coll (flat _) (feat A)-1/n) + f*coll b (feat A) +
    (1-f)*(1-r)*ind (Bad A) + u + 16/(n:ℝ)^4 * triples (extra A) + t

theorem bad_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (A : Arr F n m) (ha : Bad A) (prr : 0 ≤ r) (rr : r ≤ 1)
    (pt : 0 ≤ t) : charge p A f u b r t := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have q : triples (extra A) = (n:ℝ)^3 := by
    have z (i j k : Fin n) : extra A i j k := ⟨i,by simp only [bad_feat ha]⟩
    simp [triples,z]; ring
  rw [charge,bad_coll ha,bad_coll ha,yes ha,q,
    show 16/(n:ℝ)^4 * (n:ℝ)^3 = 16*(1/n) by field_simp]
  have g := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left prr (sub_le_self 1 a.pos))
    (one_div_pos.mpr np).le
  have o := mul_le_mul_of_nonneg_right rr (one_div_pos.mpr np).le
  linarith only [pr_le (joint p) (fun y => Bad (add y A)),o,g,a.nonneg,one_div_pos.mpr np,pt]

theorem regular_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    (prr : 1/2 ≤ r) (rr : r ≤ 1) (pt : 0 ≤ t)
    (base : pr (joint p) (fun y => Bad (add y A)) ≤
      (1-f)*r*coll (flat _) (feat A) + f*coll b (feat A) + u + t) :
    charge p A f u b r t := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sn : size (Fin n) = n := by simp [size]
  have fp := a.pos
  rw [charge,no ha,mul_zero,_root_.add_zero]
  by_cases big : size (Fin n)^3 ≤ 16*triples (extra A)
  · rw [sn] at big
    have q : 1/(n:ℝ) ≤ 16/(n:ℝ)^4 * triples (extra A) := by field_simp;linarith
    have g := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (show 0 ≤ r by linarith) (sub_le_self 1 a.pos)) (one_div_pos.mpr np).le
    linarith only [q,g,mul_le_mul_of_nonneg_right rr (one_div_pos.mpr np).le,base]
  have e := fourth_probe a p h (feat A) 0
  simp only [lin_out,out_bad] at e
  have g := fourth_small (feat A) (extra A) (fun _ _ _ j eq => ⟨j,eq⟩) big
  have lo := coll_floor (feat A)
  rw [sn] at g lo
  have z : 0 ≤ triples (extra A) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have q := mul_le_mul_of_nonneg_right prr (sub_nonneg.mpr lo)
  linarith only [e,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr a.cap),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr a.cap),pt,
    show 0 ≤ f*(16/(n:ℝ)^4 * triples (extra A)) by positivity]
