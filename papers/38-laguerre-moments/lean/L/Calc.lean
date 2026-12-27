module
public import L.Engine
@[expose] public section
namespace Lag.Pack
open Cert Ball

abbrev Rep (s : ℕ → ℝ) (a : Box) (x : ℝ) := Ball.Fits s a x
def Dual (s : ℕ → ℝ) (a : DB) (x : DR) := Rep s a.v x.v ∧ Rep s a.w x.w
def Pair (s : ℕ → ℝ) (a : CB) (x : CR) := Dual s a.a x.a ∧ Dual s a.b x.b

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem rep_num (n : ℕ) : Rep s (num n) (n:ℝ) := fits_nat hs _
theorem rep_zero : Rep s 0 0 := by simpa using! rep_num hs 0

theorem rep_fixed {m n : ℕ} (hn : 0 < n) (hd : n ∣ m*scale) :
    Rep s (fixed m n) ((m:ℝ)/n) := by
  have he : ((m*scale/n:ℕ):ℝ)*n = m*(scale:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hp : 0 < (scale:ℝ) := Nat.cast_pos.mpr scale_pos
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [show (m:ℝ)/n = ↑(m*scale/n:ℕ)/(scale:ℝ) from (div_eq_div_iff hx.ne' hp.ne').mpr he.symm]
  exact fits_plain hs _

theorem rep_frac (m n : ℕ) (hn : 0 < n) : Rep s (frac m n) ((m:ℝ)/n) := by
  refine (fits_plain hs (m*scale/n)).enlarge (fun _ => ?_)
  have hp : 0 < (scale:ℝ) := Nat.cast_pos.mpr scale_pos
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',←mul_div_assoc,Nat.cast_one,abs_le]
  have h₁ : ((m*scale/n:ℕ):ℝ)*n ≤ m*(scale:ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
  have h₂ : (m:ℝ)*scale < n * (((m*scale/n:ℕ):ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ (m*scale) hn
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hx];nlinarith
  rw [sub_le_iff_le_add,div_le_iff₀ hx];nlinarith

theorem rep_wide {n : ℕ} {x : ℝ} (hx : |x| ≤ n) : Rep s (wide n) x := by
  refine (rep_zero hs).enlarge (fun _ => ?_)
  rw [sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem rep_neg {a : Box} {x : ℝ} (ha : Rep s a x) : Rep s (-a) (-x) := by
  rw [←zero_sub]
  exact (rep_zero hs).sub ha

theorem rep_lump {n : ℕ} {x y : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ n) :
    Dual s (lump n) ⟨x,y⟩ := ⟨rep_wide hs hx,rep_wide hs hy⟩

namespace Dual
variable {a b : DB} {x y : DR}

theorem fix {c : Box} {r : ℝ} (hc : Rep s c r) : Dual s (D.fix c) (D.fix r) :=
  ⟨hc,rep_zero hs⟩
theorem neg (ha : Dual s a x) : Dual s (-a) (-x) :=
  ⟨rep_neg hs ha.1,rep_neg hs ha.2⟩
omit hs in
theorem add (ha : Dual s a x) (hb : Dual s b y) : Dual s (a+b) (x+y) :=
  ⟨ha.1.add hb.1,ha.2.add hb.2⟩
omit hs in
theorem sub (ha : Dual s a x) (hb : Dual s b y) : Dual s (a-b) (x-y) :=
  ⟨ha.1.sub hb.1,ha.2.sub hb.2⟩
theorem mul (ha : Dual s a x) (hb : Dual s b y) : Dual s (a*b) (x*y) :=
  ⟨ha.1.mul hs hb.1,(ha.2.mul hs hb.1).add (ha.1.mul hs hb.2)⟩
theorem div (ha : Dual s a x) (hb : Dual s b y) : Dual s (a/b) (x/y) :=
  ⟨ha.1.div hs hb.1,(ha.2.sub ((ha.1.div hs hb.1).mul hs hb.2)).div hs hb.1⟩
theorem scaleBy {c : Box} {r : ℝ} (ha : Dual s a x) (hc : Rep s c r) :
    Dual s (times c a) (D.fix r*x) := by
  refine ⟨hc.mul hs ha.1,?_⟩
  simp only [times,D.mul_w,D.fix_w,D.fix_v,zero_mul,zero_add]
  exact hc.mul hs ha.2

end Dual
end Lag.Pack
