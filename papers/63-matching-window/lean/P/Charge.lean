module
public import P.Columns

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {D : Data} {w : Fin n → ℝ} {u p : ℝ} {d : Fin n → Dist (Cell F)}

theorem abated (r : Ready D) (z : Interior D w)
    (a : Fin n → Dist F) (X : Arr F n m) (s : ℝ) (sp : 1 ≤ s)
    (h : charge a X (D.mist (size (Fin n))) u (z.bias r) (D.stayAt (size (Fin n)) s) D.t) :
    pr (joint a) (fun x => Bad (add x X)) ≤
    D.A (size (Fin n)) s * off (size (Fin n)) (coll (flat _) (feat X)) +
    D.mist (size (Fin n))*coll (z.bias r) (feat X) +
    (D.Bstep (size (Fin n)) s - 16/size (Fin n))*ind (Bad X) + u*(1-ind (Bad X)) +
    16/(size (Fin n))^4*triples (Expo.extra X) + D.t := by
  have np := size_pos (Fin n)
  have big : 0 < 1-1/size (Fin n) := by
    rw [sub_pos,div_lt_iff₀ np]
    linarith [z.room.floor r]
  by_cases v : Bad X
  · have t : triples (Expo.extra X) = size (Fin n)^3 := by
      have e (i j k : Fin n) : Expo.extra X i j k := ⟨i,by simp only [bad_feat v]⟩
      simp [triples,e,size]; ring
    rw [bad_coll v,bad_coll v,yes v,t,off,div_self big.ne',
      show 16/size (Fin n)^4 * size (Fin n)^3 = 16/size (Fin n) by field_simp]
    linarith only [total_prob D (size (Fin n)) s,pr_le (joint a) (fun x => Bad (add x X)),r.tp]
  rw [charge,no v,mul_zero,_root_.add_zero,
    show (n:ℝ) = size (Fin n) by simp [size]] at h
  rw [no v,mul_zero,_root_.add_zero,sub_zero,mul_one]
  have l := sub_nonneg.mpr (coll_floor (feat X))
  have g : coll (flat _) (feat X)-1/size (Fin n) ≤
      off (size (Fin n)) (coll (flat _) (feat X)) := by
    rw [off,le_div_iff₀ big]
    exact mul_le_of_le_one_right l (sub_le_self _ (one_div_pos.mpr np).le)
  rw [← Data.A] at h
  linarith only [h,mul_le_mul_of_nonneg_left g (A_range r z.room sp).1]

def tail (D : Data) (w : Fin n → ℝ) :=
  exp (1/(D.l*size (Fin n))-D.l*total w)

theorem raw_step (r : Ready D) (z : Interior D w) (odd : (2:F) ≠ 0)
    (g : Arc F D.c) (l : D.l = rate p) (h : ∀ i, Good p (w i) (d i))
    (e : m+1+k=n) (hk : 3 ≤ k) :
    pr (entries (bareLaw d (m+1))) Bad ≤
    D.A (size (Fin n)) (k+1) * off (size (Fin n))
      (avg (entries (bareLaw d m)) (fun X => coll (flat _) (feat X))) +
    D.mist (size (Fin n))*avg (entries (bareLaw d m)) (fun X => coll (z.bias r) (feat X)) +
    (D.Bstep (size (Fin n)) (k+1) - 16/size (Fin n))*pr (entries (bareLaw d m)) Bad +
    tail D w*(1-pr (entries (bareLaw d m)) Bad) +
    16/(size (Fin n))^4*avg (entries (bareLaw d m)) (fun X => triples (Expo.extra X)) +
    D.t := by
  have a := z.layer r
  have b : Layer (D.l*size (Fin n)) D.l w (z.bias r) (D.mist (size (Fin n))) (tail D w) :=
    ⟨a.lp,a.lb,a.matchWt,a.thick,a.width,a.first,le_rfl⟩
  have t : ∀ i, DecayLaw D.l (w i) (forget (d i)) := by rw [l]; exact fun i => (h i).decay
  have sp : 1 ≤ (k+1:ℝ) := by simp
  have hz := z.room.rate r sp
  have y := avg_le (entries (bareLaw d m)) fun W =>
    abated r z (u:=tail D w) (fun i => forget (d i)) W (k+1) sp
      (conditional odd b _ t W g (by omega : m+(k+1)=n) hz hk (z.leverage r hz.ps))
  simp only [avg_add,avg_mul,avg_sub,avg_off,avg_const] at y
  rw [pr,split_entries]
  exact y
