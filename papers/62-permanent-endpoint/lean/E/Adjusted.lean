module
public import E.Distinct

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset
open scoped Classical

theorem avg_off {I : Type} [Fintype I] (p : Dist I) (f : I → ℝ) (n : ℝ) :
    avg p (fun i => off n (f i)) = off n (avg p f) := by
  simp only [off,div_eq_mul_inv,avg_rmul,avg_sub,avg_const]

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {D : Data} {w : Fin n → ℝ}

theorem adjusted (r : Ready D) (z : Interior D w)
    (p : Fin n → Dist F) (X : Arr F n m) (s : ℝ) (sp : 1 ≤ s)
    (h : charge p X (D.mist (size (Fin n))) D.u (z.bias r) (D.stayAt (size (Fin n)) s) D.t) :
    pr (joint p) (fun x => Bad (add x X)) ≤
    D.A (size (Fin n)) s * off (size (Fin n)) (coll (flat _) (feat X)) +
    D.mist (size (Fin n))*coll (z.bias r) (feat X) +
    (D.Bstep (size (Fin n)) s - 16/size (Fin n))*ind (Bad X) + D.u +
    16/(size (Fin n))^4*triples (extra X) + D.t := by
  have np := size_pos (Fin n)
  have big : 0 < 1-1/size (Fin n) := by
    rw [sub_pos,div_lt_iff₀ np]
    linarith [z.room.floor r]
  by_cases v : Bad X
  · have t : triples (extra X) = size (Fin n)^3 := by
      have e (i j k : Fin n) : extra X i j k := ⟨i,by simp only [bad_feat v]⟩
      simp [triples,e,size]; ring
    rw [bad_coll v,bad_coll v,yes v,t,off,div_self big.ne',
      show 16/size (Fin n)^4 * size (Fin n)^3 = 16/size (Fin n) by field_simp]
    linarith only [total_prob D (size (Fin n)) s,pr_le (joint p) (fun x => Bad (add x X)),
      r.tp,(z.layer r).nonneg]
  rw [charge,no v,mul_zero,_root_.add_zero,
    show (n:ℝ) = size (Fin n) by simp [size]] at h
  rw [no v,mul_zero,_root_.add_zero]
  have a := sub_nonneg.mpr (coll_floor (feat X))
  have g : coll (flat _) (feat X)-1/size (Fin n) ≤
      off (size (Fin n)) (coll (flat _) (feat X)) := by
    rw [off,le_div_iff₀ big]
    exact mul_le_of_le_one_right a (sub_le_self _ (one_div_pos.mpr np).le)
  rw [← A] at h
  linarith only [h,mul_le_mul_of_nonneg_left g (A_range r z.room sp).1]
