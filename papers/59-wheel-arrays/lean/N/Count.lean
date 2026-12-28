module
public import N.Board
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Shift
open Function Finset
variable {m : ℕ} [NeZero m]

def score (d u : Bool) (p : Port m) : ZMod m :=
  if p.1 = d then (if d then p.2 else p.2 + digit m u) else -p.2

omit [NeZero m] in
theorem unit (r c : Bool) (e : Edge m) (a : localType false r e) (b : localType true c e) :
    score false r (port false r e) + score true c (port true c e) = digit m (r && c) := by
  obtain ⟨t,u,i⟩ := e
  cases r <;> cases c <;> cases t <;> cases u <;>
    simp [localType,score,port,idx,digit] at a b ⊢

theorem cancel (d u : Bool) : (∑ p : Port m, score d u p) = (0 : ZMod m) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases d <;> simp [score,sum_add_distrib,ZMod.card,nsmul_eq_mul]
  all_goals rw [Finset.sum_neg_distrib]; simp

def marked (f : I m → Bool) := univ.filter (fun i => f i)

omit [NeZero m] in
theorem total (f : I m → Bool) :
    (∑ i, digit m (f i)) = ((marked f).card : ZMod m) := by
  simp [marked,digit]

theorem need {T : Types m} {f} (h : valid T f) :
    m ∣ (marked (T false)).card * (marked (T true)).card := by
  let s := fun d (i j : I m) => score d (T d i) (port d (T d i) (f (make d i j)))
  have z (d : Bool) (i : I m) : (∑ j, s d i j) = (0 : ZMod m) := by
    rw [←cancel d (T d i)]
    exact Fintype.sum_equiv (Equiv.ofBijective _ (onto h d i)) _ _ (fun _ => rfl)
  have eq (i j) : digit m (T false i) * digit m (T true j) =
      s false i j + s true j i := by
    have a := unit (T false i) (T true j) (f (i,j)) (coord _ _ (h.1 (i,j)) false) (coord _ _ (h.1 (i,j)) true)
    change _ = score false (T false i) (port false (T false i) (f (i,j))) + score true (T true j) (port true (T true j) (f (i,j)))
    rw [a]
    cases T false i <;> cases T true j <;> simp [digit]
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,←total,←total,sum_mul]
  simp only [mul_sum,eq,sum_add_distrib,z,sum_const_zero]
  rw [sum_comm]
  simp [z]
