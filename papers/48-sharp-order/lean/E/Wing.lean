module
public import E.Cubic

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def Wing (T : Cube F n) (x i j : V F n) (a : V F n → F) :=
  ∀ y, NullAt (T x) y → ∀ v w, T y v w = a v * T y j w + a w * T y j v ∧
    T y i v = T y i j * a v

def Tag (T : Cube F n) (x i j v : V F n) : F × F × F := (T x i v,T x j v,T i j v)
def Quiet (T : Cube F n) (x j r : V F n) := ∀ y, NullAt (T x) y → T y j r = 0
def Rich (T : Cube F n) := ∀ x i j, ∃ r s, Tag T x i j (unitV F r) = Tag T x i j (unitV F s) ∧
  T (unitV F r) ≠ T (unitV F s)

namespace Cubic
variable {T : Cube F n} (h : Cubic T)
include h
theorem wing_of_side {x z i j : V F n}
    (l : ∀ t, NullAt (T x) t → T t i j ≠ 0 → Pivot (T t) i j)
    (kz : NullAt (T x) z) (hz : T z i j ≠ 0)
    (side : ∀ y, NullAt (T x) y → T y i j = 0 → ∀ v, T y i v = 0) :
    Wing T x i j (fun v => T z i v / T z i j) := by
  let a := fun v => T z i v / T z i j
  have row (y : V F n) (ky : NullAt (T x) y) (v : V F n) : T y i v = T y i j * a v := by
    let c := T y i j / T z i j
    have e := side _ (h.ker_sub ky (h.ker_smul c kz))
      (by rw [h.sub,h.smul,div_mul_cancel₀ _ hz,sub_self]) v
    rw [h.sub,h.smul] at e
    rw [sub_eq_zero.mp e]
    unfold a c
    ring
  have p (y : V F n) (ky : NullAt (T x) y) (hy : T y i j ≠ 0) (v w : V F n) :
      T y v w = a v * T y j w + a w * T y j v := by
    apply mul_left_cancel₀ hy
    rw [l _ ky hy v w,row y ky v,row y ky w]
    ring
  intro y ky v w
  refine ⟨?_,row y ky v⟩
  by_cases e : T y i j = 0
  · have g := p (z+y) (h.ker_plus kz ky) (by rw [h.plus,e,_root_.add_zero];exact hz) v w
    simp only [h.plus] at g
    change _ = a v * _ + a w * _
    linear_combination g - p z kz hz v w
  exact p y ky e v w

theorem lift_zero {x i j : V F n} (hh : T x i j ≠ 0) (p : Pivot (T x) i j)
    (d : V F n) (kj : ∀ y, NullAt (T x) y → T d j y = 0)
    (ki : T d j i = 0) (k : T d j j = 0) (v : V F n) : T d j v = 0 := by
  have e := kj _ (h.adjust hh p v)
  simpa only [(h.pol d).sub,(h.pol d).smul,ki,k,mul_zero,sub_zero] using e

theorem tag_equal {x i j : V F n} {a : V F n → F} (w : Wing T x i j a)
    (hh : T x i j ≠ 0) (p : Pivot (T x) i j) (hj : ∀ t, T t j j = 0)
    {r s : V F n} (e : Tag T x i j r = Tag T x i j s)
    (b : ∀ y, NullAt (T x) y → T y j (r-s) = 0) : T r = T s := by
  simp only [Tag,Prod.mk.injEq] at e
  have k : NullAt (T x) (r-s) := by
    intro t
    apply mul_left_cancel₀ hh
    rw [p t _, (h.pol x).sub i,(h.pol x).sub j,e.1,e.2.1,sub_self,sub_self]
    ring
  have l := h.lift_zero hh p (r-s) (fun y ky => by
      rw [(h.pol _).sym,h.rot]
      exact b y ky)
    (by rw [(h.pol _).sym,h.rot,(h.pol i).sub,e.2.2,sub_self]) (hj _)
  funext u v
  apply sub_eq_zero.mp
  rw [← h.sub,(w _ k u v).1,l,l,mul_zero,mul_zero,zero_add]

theorem anchor {x i j : V F n} {a : V F n → F} (w : Wing T x i j a)
    (hh : T x i j ≠ 0) (p : Pivot (T x) i j) (hj : ∀ t, T t j j = 0)
    (rich : Rich T) {z : V F n} (kz : NullAt (T x) z) (hz : T z i j ≠ 0) (y : V F n) (ky : NullAt (T x) y) : a y = 0 := by
  obtain ⟨r,s,e,ne⟩ := rich x i j
  let d := unitV F r - unitV F s
  have kd : NullAt (T x) d := by
    simp only [Tag,Prod.mk.injEq] at e
    intro t
    apply mul_left_cancel₀ hh
    rw [p t _]
    simp only [d,(h.pol x).sub,e.1,e.2.1,sub_self,zero_mul,mul_zero,zero_add]
  have ec := congrArg (fun t => t.2.2) e
  change T i j (unitV F r) = T i j (unitV F s) at ec
  have z0 : T d i j = 0 := by rw [h.rot];simp only [d,(h.pol i).sub,ec,sub_self]
  have ad : a d = 0 := by
    have g := (w z kz d i).2
    rw [(h.pol z).sym,h.swap,(h.pol d).sym,(w d kd z i).2,z0,zero_mul] at g
    exact (mul_eq_zero.mp g.symm).resolve_left hz
  by_contra hy
  apply ne
  refine h.tag_equal w hh p hj e ?_
  intro t kt
  have g := (w y ky d t).1
  rw [h.swap,(w d kd y t).1,ad,zero_mul,zero_add,
    (h.pol d).sym j y,h.rot d y] at g
  rw [(h.pol _).sym j (unitV F r - unitV F s),h.swap,(h.pol d).sym t j]
  apply (mul_eq_zero.mp (show a y * T d j t = 0 from ?_)).resolve_left hy
  linear_combination g
