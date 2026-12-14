import Mathlib.Tactic.LinearCombination
import Ramsey.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! A direction coloring for any number t of colors. Two distinct slopes
are reserved for each color. Their intersection supplies a forbidden leaf. -/
namespace DoubleStar
noncomputable section
variable {p t : ℕ} [Fact p.Prime] [NeZero t]
abbrev Pt (p : ℕ) := ZMod p × ZMod p
def slope (x y : Pt p) := (y.2 - x.2) / (y.1 - x.1)
def plane (p t : ℕ) [Fact p.Prime] [NeZero t] : Coloring (Pt p) (Fin t) where
  col x y := ⟨(slope x y).val % t, Nat.mod_lt _ (NeZero.pos _)⟩
  symm x y := by
    have h : slope x y = slope y x := by
      unfold slope
      rw [← neg_sub x.2 y.2,← neg_sub x.1 y.1, neg_div_neg_eq]
    simp [h]

lemma on_line {x z : Pt p} (u : ZMod p) (c : Fin t) (hu : u.val % t = c.val)
    (hz : z ≠ x) (line : z.2 - x.2 = u * (z.1 - x.1)) :
    (plane p t).col x z = c := by
  have h : z.1 - x.1 ≠ 0 := by
    intro e
    rw [e,mul_zero] at line
    exact hz (Prod.ext (sub_eq_zero.mp e) (sub_eq_zero.mp line))
  have m : slope x z = u := by rw [slope,line,mul_div_cancel_right₀ _ h]
  apply Fin.ext; change (slope x z).val % t = c.val; rw [m,hu]

theorem frame_plane (hp : 2*t ≤ p) : Frame (plane p t) 1 := by
  intro x y c h
  have ht : 0 < t := NeZero.pos _
  let u : ZMod p := c.val
  let v : ZMod p := ↑(c.val+t)
  have hu : u.val = c.val := ZMod.val_natCast_of_lt (by omega)
  have hv : v.val = c.val+t := ZMod.val_natCast_of_lt (by omega)
  have a : u.val % t = c.val := by rw [hu,Nat.mod_eq_of_lt c.isLt]
  have b : v.val % t = c.val := by rw [hv,Nat.add_mod_right,Nat.mod_eq_of_lt c.isLt]
  have ne : u-v ≠ 0 := sub_ne_zero.mpr fun e => by rw [e,hv] at hu; omega
  suffices ∃ z, Common (plane p t) x y c z by
    obtain ⟨z,hz⟩ := this
    exact ⟨fun _ => z,fun _ _ _ => Subsingleton.elim _ _,fun _ => hz⟩
  by_cases e : x = y
  · subst y
    let z : Pt p := (x.1+1,x.2+u)
    have hz : z ≠ x := by intro H; have m := congrArg Prod.fst H; simp [z] at m
    have ok : (plane p t).col x z = c := on_line u c a hz (by simp [z])
    exact ⟨z,hz,hz,ok,ok⟩
  let w := (y.2 - v*y.1 - x.2 + u*x.1)/(u-v)
  let z : Pt p := (w,x.2 + u*(w-x.1))
  have l : z.2-x.2 = u*(z.1-x.1) := by simp [z]
  have r : z.2-y.2 = v*(z.1-y.1) := by
    have g : w*(u-v) = y.2 - v*y.1 - x.2 + u*x.1 := div_mul_cancel₀ _ ne
    dsimp [z]; linear_combination g
  have hc := h.resolve_left e
  have zx : z ≠ x := by
    intro hz; rw [hz] at r
    exact hc (((plane p t).symm x y).trans (on_line v c b e r))
  have zy : z ≠ y := by
    intro hz; rw [hz] at l
    exact hc (on_line u c a (Ne.symm e) l)
  exact ⟨z,zx,zy,on_line u c a zx l,on_line v c b zy r⟩

theorem all_colors (t : ℕ) (ht : 4 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ 2*t ≤ p ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ a n, a = (p*p-1)*r ∧ n = p*p*(2*r) ∧ 2*a+2 < n ∧ Bad t a a n := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (2*t)
  haveI : Fact p.Prime := ⟨prime⟩
  haveI : NeZero t := ⟨by omega⟩
  refine ⟨p,prime,hp,?_⟩
  intro r hr
  have pos : 1 ≤ p*p := by nlinarith
  have e : (p*p-1)*r+r = p*p*r := by rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  have d : p*p*(2*r) = 2*(p*p*r) := by ring
  refine ⟨(p*p-1)*r,p*p*(2*r), rfl,rfl,by omega,?_⟩
  have h : Fintype.card (Pt p) = p*p := by simp [Pt,ZMod.card]
  have w := frame_bound (plane p t) (frame_plane hp) (2*r) ((p*p-1)*r) ((p*p-1)*r) (by rw [h];omega)
  rwa [h] at w
end
end DoubleStar
