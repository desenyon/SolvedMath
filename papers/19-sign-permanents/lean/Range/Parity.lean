module
public import Range.Columns

@[expose] public section
noncomputable section
namespace SignRange
open Finset

variable {R : Type*} [CommRing R]

theorem squash (z x : R) (hx : x*x=0) (d : ℕ) :
    x*(z+x)^d = x*z^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,mul_add,mul_right_comm x _ x,hx]
    ring

theorem linear (z x : R) (hx : x*x=0) (d : ℕ) :
    (z+x)^(d+1) = z^(d+1) + (d+1:R)*x*z^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,mul_add,mul_comm ((z+x)^(d+1)) x,squash z x hx,ih]
    push_cast
    ring

theorem crossing (z x : R) (hx : x*x=0) (m d : ℕ) (hd : 0<d) (hm : d<m) :
    (z+x)^(m-d)*(z-x)^m - (z+x)^m*(z-x)^(m-d) =
      (-2*d:R)*x*z^(2*m-(d+1)) := by
  obtain _|d := d
  · omega
  let l := m-(d+1)
  have e : (z+x)^l*(z-x)^l = z^(2*l) := by
    rw [← mul_pow,pow_mul]
    congr 1
    rw [show (z+x)*(z-x)=z^2-x*x by ring,hx,sub_zero]
  have h : (z-x)^(d+1)-(z+x)^(d+1) = (-2*((d: R)+1))*x*z^d := by
    rw [sub_eq_add_neg z x,linear z (-x) (by simpa using hx),linear z x hx]
    ring
  change (z+x)^l * (z-x)^m - (z+x)^m * (z-x)^l = _
  calc
    _ = ((z+x)^l*(z-x)^l)*((z-x)^(d+1)-(z+x)^(d+1)) := by
      have a (t : R) : t^m = t^l*t^(d+1) := by
        rw [← pow_add,show l+(d+1)=m by unfold l; omega]
      rw [a (z-x),a (z+x)]
      ring
    _ = _ := by
      rw [e,h,show 2*m-(d+1+1)=2*l+d by unfold l; omega,pow_add]
      push_cast
      ring

theorem vanish {J : Type*} {s : Finset J} {x : J → R} (hx : ∀ i, x i*x i=0)
    {i : J} (hi : i ∈ s) : (∏ j ∈ s, x j) * x i = 0 := by
  classical
  rw [← prod_erase_mul _ _ hi,mul_assoc,hx,mul_zero]

def sign (b : Bool) : ℤ := if b then 1 else -1
def signedSum {J : Type*} (x : J → R) (s : Finset J) (f : J → Bool) :=
  ∑ i ∈ s, (sign (f i):R)*x i

def Allowed {J : Type*} (x : J → R) (s : Finset J) (z a : R) :=
  ∃ f : J → Bool, a=z+signedSum x s f

variable {J : Type*} [DecidableEq J] {x : J → R} {s : Finset J} {i : J}

theorem allow_add (hi : i ∉ s) (z a : R) (b : Bool)
    (h : Allowed x s (z+(sign b:R)*x i) a) : Allowed x (insert i s) z a := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨Function.update f i b,?_⟩
  rw [signedSum,signedSum,sum_insert hi,Function.update_self,add_assoc]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

omit [DecidableEq J] in
theorem allow_absorb (hx : ∀ i, x i*x i=0) (s : Finset J) (z a : R)
    (h : Allowed x s z a) :
    (∏ j ∈ s, x j)*a=(∏ j ∈ s, x j)*z := by
  obtain ⟨f,rfl⟩ := h
  rw [mul_add,signedSum,mul_sum]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro j hj
  rw [mul_left_comm,vanish hx hj,mul_zero]

def factor : ℕ → ℤ
  | 0 => 4
  | 1 => 4
  | d+2 => (-2*(d+1:ℤ))*factor (d+1)

theorem factor_step (d : ℕ) (hd : 0<d) : factor (d+1) = (-2*(d:ℤ))*factor d := by
  cases d with
  | zero => omega
  | succ k => rw [factor]; push_cast; rfl

theorem factor_ne (d : ℕ) : factor d ≠ 0 := by
  induction d with
  | zero => simp [factor]
  | succ d ih =>
    by_cases hd : d=0
    · simp [hd,factor]
    rw [factor_step _ (by omega)]
    exact mul_ne_zero (mul_ne_zero (by decide) (by exact_mod_cast hd)) ih

end SignRange
