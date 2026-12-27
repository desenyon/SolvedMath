module
public import K.Chiral
@[expose] public section
namespace Orbit
open Matrix
variable {m : ℕ}
def extra (a : Vec) (d : D) := if h : d.val < 2 then a ⟨d.val,h⟩ else zed
def testData (l r : Rows m) (i : Fin m) : Form :=
  fun d => (extra (l i) d,bar (extra (r i) d))
def testSmall (l r : Rows m) := (fun s => (ascending 0 s,acc s)) (build _ (testData l r))
theorem small_value (l r : Rows m) (g : G) (h : testSmall l r = (true,g)) :
    (tensors l r).permanent = val g := by
  have eq : tensors l r = paired (fun i => look true (testData l r i))
      (fun i => look false (testData l r i)) := by
    ext i j
    simp only [tensors,paired,of_apply,look,side,Bool.false_eq_true,↓reduceIte,testData,
      val_bar,Fin.sum_univ_two,Fin.sum_univ_four]
    have z (a : Vec) : extra a 2 = zed := rfl
    have w (a : Vec) : extra a 3 = zed := rfl
    simp only [z,w,val_zed,zero_mul,add_zero]
    rfl
  rw [eq]
  exact result_per m _ h

theorem tval : T.permanent = 6 := by
  rw [T,small_value mv nv (6,0) (by decide +kernel)]
  norm_num [val]
theorem bval : B.permanent = 432 := by
  change (tensors bv bv).permanent = _
  rw [small_value bv bv (432,0) (by decide +kernel)]
  norm_num [val]
end Orbit
