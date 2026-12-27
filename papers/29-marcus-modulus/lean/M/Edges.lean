module
public import M.Slab

@[expose] public section
noncomputable section
namespace Modulus.Cert
open Real

abbrev Below (x l : ℚ) := Good l ∧ upper l ≤ x
abbrev Above (x h : ℚ) := 0 < x ∧ Good (-h) ∧ x * upper (-h) ≤ 1

theorem below {x l : ℚ} (h : Below x l) : (l:ℝ) ≤ log x := by
  have he := (exp_upper h.1.1 h.1.2).trans (show (upper l:ℝ) ≤ x by exact_mod_cast h.2)
  exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

theorem above {x h : ℚ} (a : Above x h) : log x ≤ (h:ℝ) := by
  have hx : (0:ℝ) < x := by exact_mod_cast a.1
  have he := exp_upper a.2.1.1 a.2.1.2
  rw [Rat.cast_neg,exp_neg] at he
  rw [log_le_iff_le_exp hx,←div_le_one (exp_pos _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left he hx.le).trans (by exact_mod_cast a.2.2)

abbrev XL (x h : ℚ) := x = 0 ∨ Above x h
theorem xl_ub {x h : ℚ} (a : XL x h) : xl (x:ℝ) ≤ ↑(x*h) := by
  rcases a with rfl|e
  · simp [xl]
  rw [Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (above e) (by exact_mod_cast e.1.le)

structure Six where
  l : ℚ
  m : ℚ
  n : ℚ
  lm : ℚ
  ln : ℚ
  mn : ℚ

namespace Six
variable (T : Six)

abbrev Valid (x y z : ℚ) :=
  XL x T.l ∧ XL y T.m ∧ XL z T.n ∧ XL (x+y) T.lm ∧ XL (x+z) T.ln ∧ XL (y+z) T.mn

def ceiling (x y z : ℚ) :=
  (x*T.l+y*T.m+z*T.n)/3+((x+y)*T.lm+(x+z)*T.ln+(y+z)*T.mn)/6

theorem bound {x y z : ℚ} (h : T.Valid x y z) :
    tri x y z ≤ (T.ceiling x y z:ℝ) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have h1 := xl_ub a
  have h2 := xl_ub b
  have h3 := xl_ub c
  have h4 := xl_ub d
  have h5 := xl_ub e
  have h6 := xl_ub f
  unfold tri ceiling
  push_cast at *
  linarith only [h1,h2,h3,h4,h5,h6]

end Six

def off (B : Band) (m : ℚ) := B.a*m+B.b
def fee (B : Band) (m : ℚ) := B.c*m+B.d

abbrev Allowed (B : Band) (m : ℚ) (T : Six) :=
  0 ≤ m ∧ m ≤ 1 ∧ -m ≤ off B m ∧ off B m ≤ m ∧
  T.Valid (1-m) ((m+off B m)/2) ((m-off B m)/2)

def edgeMax (B : Band) (m s u v : ℚ) (T : Six) :=
  -m*u - (1-m)*v + T.ceiling (1-m) ((m+off B m)/2) ((m-off B m)/2) - fee B m + m*s

theorem edge_max {B : Band} {s q u v m : ℚ} {T : Six} (a : Allowed B m T)
    (hu : Below q u) (hv : Below (1-q) v) :
    B.edge s q m ≤ (edgeMax B m s u v T:ℝ) := by
  obtain ⟨h1,h2,_,_,h⟩ := a
  have he := T.bound h
  have hh := mul_le_mul_of_nonneg_left (below hu) (show (0:ℝ) ≤ m by exact_mod_cast h1)
  have hk := mul_le_mul_of_nonneg_left (below hv)
    (show (0:ℝ) ≤ 1-(m:ℝ) from sub_nonneg.mpr (by exact_mod_cast h2))
  unfold Band.edge entropyLine curve Band.offset Band.charge edgeMax fee
  unfold off at he ⊢
  push_cast at he hk ⊢
  linarith only [he,hh,hk]

end Modulus.Cert
