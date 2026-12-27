module
public import K.Gram
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Orbit
open MvPolynomial Complex

abbrev G := ℤ × ℤ
def times (z w : G) : G := (z.1*w.1 - z.2*w.2,z.1*w.2+z.2*w.1)
def plus (z w : G) : G := (z.1+w.1,z.2+w.2)
def bar (z : G) : G := (z.1,-z.2)
def o : G := (1,0)
def zed : G := (0,0)

noncomputable def val (z : G) : ℂ := z.1 + z.2*I
@[simp] theorem val_times (z w : G) : val (times z w) = val z * val w := by
  simp only [times,val,Int.cast_sub,Int.cast_mul,Int.cast_add]
  have hi : I^2 = -1 := by rw [sq,I_mul_I]
  ring_nf
  rw [hi]
  ring
@[simp] theorem val_plus (z w : G) : val (plus z w) = val z + val w := by
  simp [val,plus]
  ring
@[simp] theorem val_o : val o = 1 := by simp [val,o]
@[simp] theorem val_zed : val zed = 0 := by simp [val,zed]
@[simp] theorem val_bar (z : G) : val (bar z) = star (val z) := by
  simp [val,bar,Complex.star_def]

abbrev D := Fin 4
abbrev E := ℕ × ℕ × ℕ × ℕ
abbrev Pair := G × G
abbrev Item := E × Pair
abbrev Tape := List Item
abbrev Form := D → Pair

def side (b : Bool) (z : Pair) : G := if b then z.1 else z.2
def both (f : G → G → G) (x y : Pair) : Pair := (f x.1 y.1, f x.2 y.2)
theorem side_both (f : G → G → G) (x y : Pair) (b : Bool) :
    side b (both f x y) = f (side b x) (side b y) := by cases b <;> rfl

def key (e : E) := ((e.1*32 + e.2.1)*32 + e.2.2.1)*32 + e.2.2.2
def raiseAt (e : E) (i : D) : E :=
  if i.val = 0 then (e.1+1,e.2) else if i.val = 1 then (e.1,e.2.1+1,e.2.2)
  else if i.val = 2 then (e.1,e.2.1,e.2.2.1+1,e.2.2.2)
  else (e.1,e.2.1,e.2.2.1,e.2.2.2+1)

noncomputable def ex (e : E) : D →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (fun i => if i.val = 0 then e.1 else if i.val = 1 then e.2.1 else
   if i.val = 2 then e.2.2.1 else e.2.2.2)

theorem ex0 (e : E) : ex e 0 = e.1 := by rfl
theorem ex1 (e : E) : ex e 1 = e.2.1 := by rfl
theorem ex2 (e : E) : ex e 2 = e.2.2.1 := by rfl
theorem ex3 (e : E) : ex e 3 = e.2.2.2 := by rfl

theorem ex_inj : Function.Injective ex := by
  intro a b h
  have h0 := congrArg (fun e : D →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : D →₀ ℕ => e 1) h
  have h2 := congrArg (fun e : D →₀ ℕ => e 2) h
  have h3 := congrArg (fun e : D →₀ ℕ => e 3) h
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

theorem ex_raise (e : E) (i : D) : ex (raiseAt e i) = Finsupp.single i 1 + ex e := by
  ext j
  have choices (x : D) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by revert x;decide
  rcases choices i with rfl|rfl|rfl|rfl <;> rcases choices j with rfl|rfl|rfl|rfl <;>
    norm_num [raiseAt,ex0,ex1,ex2,ex3,Finsupp.single_apply,add_comm]

def meld : ℕ → Tape → Tape → Tape
| 0,l,r => l ++ r
| _+1,[],r => r
| _+1,l,[] => l
| n+1,x::l,y::r =>
  if x.1 = y.1 then (x.1,both plus x.2 y.2) :: meld n l r else
  if key x.1 < key y.1 then x :: meld n l (y::r) else y :: meld n (x::l) r

noncomputable def atVal (b : Bool) (x : Item) : MvPolynomial D ℂ :=
  monomial (ex x.1) (val (side b x.2))
noncomputable def asPoly (b : Bool) (l : Tape) := (l.map (atVal b)).sum
@[simp] theorem at_cons (b : Bool) (x : Item) (l : Tape) :
    asPoly b (x::l) = atVal b x + asPoly b l := by simp [asPoly]
@[simp] theorem at_nil (b : Bool) : asPoly b [] = 0 := by simp [asPoly]

theorem meld_eval (n : ℕ) (b : Bool) (l r : Tape) :
    asPoly b (meld n l r) = asPoly b l + asPoly b r := by
  induction n generalizing l r with
  | zero => simp [meld,asPoly]
  | succ n ih =>
    cases l with
    | nil => simp [meld]
    | cons x l =>
      cases r with
      | nil => simp [meld]
      | cons y r =>
        rw [meld]
        split
        next h =>
          simp only [at_cons,ih,atVal,side_both,val_plus,map_add,h]
          ac_rfl
        next =>
          split <;> simp only [at_cons,ih] <;> ac_rfl

end Orbit
