module
public import E.Pivot

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
abbrev Cube (F : Type) (n : ℕ) := V F n → Form F n

structure Cubic (T : Cube F n) : Prop where
  pol : ∀ x, Polar (T x)
  hol : ∀ x, Hollow (T x)
  swap : ∀ x y z, T x y z = T y x z

def slices (A : Arr F (n+3) n) (x : V F (n+3)) := bil (add x A)

theorem isCubic (A : Arr F (n+3) n) : Cubic (slices A) := by
  refine ⟨fun x => bilPolar _, fun x => bilHollow _,fun x y z => ?_⟩
  change bil (add x A) y z = bil (add y A) x z
  rw [bil_flip,bil_flip (add y A)]
  unfold bil
  rw [laplace,laplace (add z (add x (add y A)))]
  apply sum_congr rfl
  intro i _
  have e := minor_flip A y x (skipAt i)
  exact congrArg (z i * ·) e

namespace Cubic
variable {T : Cube F n} (h : Cubic T)
include h

theorem rot (x y z : V F n) : T x y z = T y z x := by
  rw [h.swap,(h.pol y).sym]

theorem plus (x y u v : V F n) : T (x+y) u v = T x u v + T y u v := by
  rw [h.rot,(h.pol u).plus,← h.rot x,← h.rot y]

theorem sub (x y u v : V F n) : T (x-y) u v = T x u v - T y u v := by
  rw [h.rot,(h.pol u).sub,← h.rot x,← h.rot y]

theorem smul (a : F) (x u v : V F n) : T (a • x) u v = a * T x u v := by
  rw [h.rot,(h.pol u).smul,← h.rot x]

theorem ker_plus {x y z : V F n} (hy : NullAt (T x) y) (hz : NullAt (T x) z) :
    NullAt (T x) (y+z) :=
  fun t => by rw [(h.pol x).plus,hy t,hz t,zero_add]

theorem ker_sub {x y z : V F n} (hy : NullAt (T x) y) (hz : NullAt (T x) z) :
    NullAt (T x) (y-z) :=
  fun t => by rw [(h.pol x).sub,hy t,hz t,sub_zero]

theorem ker_smul {x y : V F n} (c : F) (hy : NullAt (T x) y) :
    NullAt (T x) (c • y) :=
  fun t => by rw [(h.pol x).smul,hy t,mul_zero]

theorem adjust {x i j : V F n} (hh : T x i j ≠ 0) (p : Pivot (T x) i j) (y : V F n) :
    NullAt (T x) (y - (T x j y / T x i j) • i - (T x i y / T x i j) • j) := by
  intro t
  rw [(h.pol x).sub,(h.pol x).sub,(h.pol x).smul,(h.pol x).smul,
    (h.pol x).sym t i,(h.pol x).sym t j]
  field_simp
  linear_combination p t y

theorem both_zero (odd : (2:F) ≠ 0) {x z y i j : V F n}
    (l : ∀ t, NullAt (T x) t → T t i j ≠ 0 → Pivot (T t) i j)
    (kz : NullAt (T x) z) (hz : T z i j ≠ 0) (ky : NullAt (T x) y) (hy : T y i j = 0)
    (u v : V F n) : T y i u * T y j v + T y i v * T y j u = 0 := by
  have a := l (z+y) (h.ker_plus kz ky) (by rw [h.plus,hy,_root_.add_zero];exact hz) u v
  have b := l (z-y) (h.ker_sub kz ky) (by rw [h.sub,hy,sub_zero];exact hz) u v
  simp only [h.plus,h.sub,hy] at a b
  apply (mul_eq_zero.mp (show 2*(T y i u*T y j v+T y i v*T y j u) = 0 from ?_)).resolve_left odd
  linear_combination 2 * l z kz hz u v - a - b

theorem choose_side (odd : (2:F) ≠ 0) {x z i j : V F n}
    (l : ∀ t, NullAt (T x) t → T t i j ≠ 0 → Pivot (T t) i j)
    (kz : NullAt (T x) z) (hz : T z i j ≠ 0) :
    (∀ y, NullAt (T x) y → T y i j = 0 → ∀ v, T y i v = 0) ∨
    (∀ y, NullAt (T x) y → T y i j = 0 → ∀ v, T y j v = 0) := by
  have w (y : V F n) (ky : NullAt (T x) y) (hy : T y i j = 0) :
      (∀ v, T y i v = 0) ∨ (∀ v, T y j v = 0) := by
    by_cases a : ∀ v, T y i v = 0
    · exact Or.inl a
    obtain ⟨u,hu⟩ := not_forall.mp a
    have b := h.both_zero odd l kz hz ky hy
    have e : T y j u = 0 := by
      apply (mul_eq_zero.mp (show (2 * T y i u) * T y j u = 0 from ?_)).resolve_left (mul_ne_zero odd hu)
      linear_combination b u u
    right
    intro v
    have f := b u v
    rw [e,mul_zero,_root_.add_zero] at f
    exact (mul_eq_zero.mp f).resolve_left hu
  by_contra! hn
  obtain ⟨⟨u,ku,hu,a,ha⟩,⟨v,kv,hv,b,hb⟩⟩ := hn
  have g := (w u ku hu).resolve_left (fun q => ha (q a))
  have f := (w v kv hv).resolve_right (fun q => hb (q b))
  rcases w (u+v) (h.ker_plus ku kv) (by rw [h.plus,hu,hv,zero_add]) with r|r
  · exact ha (by simpa only [h.plus,f a,_root_.add_zero] using r a)
  · exact hb (by simpa only [h.plus,g b,zero_add] using r b)
