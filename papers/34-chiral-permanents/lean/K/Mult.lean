module
public import K.Sparse

@[expose] public section
namespace Orbit
open MvPolynomial

def shift (l : Tape) (i : D) (a : Pair) : Tape :=
  if a = (zed,zed) then [] else l.map (fun x => (raiseAt x.1 i, both times a x.2))

def step (l : Tape) (f : Form) : Tape :=
  meld 1024 (meld 1024 (shift l 0 (f 0)) (shift l 1 (f 1)))
    (meld 1024 (shift l 2 (f 2)) (shift l 3 (f 3)))

def unitTape : Tape := [((0,0,0,0),o,o)]

def build : (n : ℕ) → (Fin n → Form) → Tape
| 0,_ => unitTape
| n+1,f => step (build n (fun j => f j.succ)) (f 0)

noncomputable def look (b : Bool) (f : Form) : D → ℂ := fun i => val (side b (f i))

theorem shift_eval (b : Bool) (l : Tape) (i : D) (a : Pair) :
    asPoly b (shift l i a) =
    monomial (Finsupp.single i 1) (val (side b a)) * asPoly b l := by
  rw [shift]
  split
  next h => subst a;cases b <;> simp [side]
  next =>
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,at_cons,at_cons,ih,mul_add]
      simp only [atVal,ex_raise,side_both,val_times,monomial_mul_monomial]

theorem step_eval (b : Bool) (l : Tape) (f : Form) :
    asPoly b (step l f) = lf (look b f) * asPoly b l := by
  simp only [step,meld_eval,shift_eval,lf,Fin.sum_univ_four,look,add_mul,add_assoc]

theorem unit_eval (b : Bool) : asPoly b unitTape = 1 := by
  have e : ex (0,0,0,0) = 0 := by
    ext i
    rcases (by decide : ∀ x : D, x=0 ∨ x=1 ∨ x=2 ∨ x=3) i with rfl|rfl|rfl|rfl <;> rfl
  cases b <;> simp [unitTape,atVal,side,e,monomial_zero']

theorem build_eval (b : Bool) (n : ℕ) (f : Fin n → Form) :
    asPoly b (build n f) = ∏ i, lf (look b (f i)) := by
  induction n with
  | zero => simp [build,unit_eval]
  | succ n ih => rw [build,step_eval,ih,Fin.prod_univ_succ]

theorem map_sum {X Y : Type} [AddCommMonoid Y] (l : List X) (f : X → Y) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  rw [←List.sum_ofFn (f:=fun i => f (l.get i))]
  rw [show (fun i => f (l.get i)) = f ∘ l.get from rfl,←List.map_ofFn,List.ofFn_get]

theorem build_sum (b : Bool) (n : ℕ) (f : Fin n → Form) {l : Tape} (h : l = build n f) :
    ∏ i, lf (look b (f i)) = ∑ j, monomial (ex (l.get j).1) (val (side b (l.get j).2)) := by
  rw [←build_eval,←h,asPoly,map_sum]
  rfl

end Orbit
