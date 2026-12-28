module
public import E.Extremal

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv Real
open scoped Classical

def temp (D : Data) := (1+D.e)*D.l
def edge (D : Data) (w : ℝ) := (1-exp (-(2*D.temp*w)))/2
def safe (D : Data) := 4*D.temp*D.B ≤ D.e/2

variable {D : Data} {x y : ℝ} {F : Type} [Field F] [Fintype F] {m n : ℕ}

theorem temp_pos (r : Ready D) : 0 < D.temp := mul_pos (by linarith [r.ep]) r.lp

theorem edge_le (D : Data) (x : ℝ) : D.edge x ≤ 1/2 := by
  rw [edge]
  linarith [exp_pos (-(2*D.temp*x))]

theorem edge_nn (r : Ready D) (p : 0 ≤ x) : 0 ≤ D.edge x := by
  rw [edge]
  have := temp_pos r
  exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    (by norm_num)

theorem edge_mono (r : Ready D) (a : x ≤ y) : D.edge x ≤ D.edge y := by
  have t := temp_pos r
  unfold edge
  gcongr

theorem edge_init (D : Data) : D.edge 1 ≤ D.temp := by
  rw [edge,mul_one]
  linarith [add_one_le_exp (-(2*D.temp))]

theorem edge_power (r : Ready D) (s : safe D) (a : 1 ≤ x) (b : x ≤ D.B) :
    D.l*x ≤ D.edge x * (1-D.edge x) := by
  have t := temp_pos r
  have p : 0 < x := by linarith
  have y := exp_down (by positivity : 0 ≤ 4*D.temp*x)
    ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*D.temp)).trans s)
  have e : exp (-(4*D.temp*x)) = exp (-(2*D.temp*x))^2 := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  rw [e] at y
  have test : D.l*x ≤ (1-D.e/2)*D.temp*x := by
    unfold temp
    have : 1 ≤ (1-D.e/2)*(1+D.e) := by nlinarith [r.eu,r.ep]
    linarith only [mul_le_mul_of_nonneg_right this (mul_pos r.lp p).le]
  unfold edge
  linarith only [test,y]

theorem edge_diff (r : Ready D) (a : 1 ≤ x) {p q : Dist F}
    (h : CeilLaw (D.edge y) p) (g : CeilLaw (D.edge x) q) :
    CeilLaw (D.edge (min D.B (y+x))) (diff p q) := by
  intro z
  have e : ∑ i, p.wt (z+i) = 1 := (Equiv.sum_comp (Equiv.addLeft z) p.wt).trans p.total
  have b := bounded_average q g (edge_nn r (by linarith : 0 ≤ x)) (edge_le D x)
    (fun i => p.wt (z+i)) (fun i => h _) e (fun i => p.pos _)
  apply le_trans b
  apply le_trans _ (sub_le_sub_left (edge_mono r (min_le_right D.B (y+x))) 1)
  have j : exp (-(2*D.temp*(y+x))) = exp (-(2*D.temp*x))*exp (-(2*D.temp*y)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold edge
  rw [j]
  exact le_of_eq (by ring)

def Admits (D : Data) (w : Fin n → ℝ) (L : Laws F n m) :=
  ∀ j i, CeilLaw (D.edge (w i)) (L j i)

theorem Admits.merge (r : Ready D) {w : Fin (n+2) → ℝ} {L : Laws F (n+2) m}
    (z : Fits D w) (h : Admits D w L) (e : Perm (Fin (n+2))) :
    Admits D (reduceWt D.B e w) (mergeL e L) := by
  intro j i
  cases i using Fin.cases with
  | zero => exact edge_diff r (z.lower _) (h j _) (h j _)
  | succ i => simpa only [mergeL,tr,add_succ,reduceWt] using h j (e i.succ.succ)

omit [Field F] in
theorem Admits.drop {w : Fin (n+3) → ℝ} {L : Laws F (n+3) m}
    (h : Admits D w L) (e : Perm (Fin (n+3))) :
    Admits D (dropWt e w) (smaller e L) := fun _ _ => h _ _
