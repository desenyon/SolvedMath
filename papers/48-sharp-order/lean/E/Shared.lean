module
public import E.Wing

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def Shared (T : Cube F n) (x i j : V F n) :=
  let a := fun v => T x i v / T x i j
  T x i j ≠ 0 ∧ Pivot (T x) i j ∧ T x i x = 0 ∧ Wing T x i j a ∧
  ∀ r : Fin n, T x i (unitV F r) ≠ 0 → Quiet T x j (unitV F r)

namespace Cubic
variable {T : Cube F n} (h : Cubic T)
include h
theorem choose_z {x i j : V F n}
    (hi : ∀ t, T t i i = 0) (hj : ∀ t, T t j j = 0)
    (hh : T x i j ≠ 0) (p : Pivot (T x) i j) :
    ∃ z, NullAt (T x) z ∧ T z i j ≠ 0 := by
  refine ⟨_,h.adjust hh p x,?_⟩
  rw [h.sub,h.sub,h.smul,h.smul,← h.rot j i i]
  simp only [hi,h.rot j i j,hj,mul_zero,sub_zero]
  exact hh

theorem shared_of_side (odd : (2:F) ≠ 0) (rich : Rich T) {x z i j : V F n}
    (l : ∀ t, NullAt (T x) t → T t i j ≠ 0 → Pivot (T t) i j)
    (hi : ∀ t, T t i i = 0) (hj : ∀ t, T t j j = 0)
    (hh : T x i j ≠ 0) (p : Pivot (T x) i j)
    (kz : NullAt (T x) z) (hz : T z i j ≠ 0)
    (side : ∀ y, NullAt (T x) y → T y i j = 0 → ∀ v, T y i v = 0) :
    Shared T x i j := by
  have w := h.wing_of_side l kz hz side
  have eq (v : V F n) : T z i v / T z i j = T x i v / T x i j := by
    have g := h.anchor w hh p hj rich kz hz _ (h.adjust hh p v)
    simp only [(h.pol z).sub,(h.pol z).smul,hi,mul_zero,sub_zero] at g
    have q := (div_eq_zero_iff.mp g).resolve_right hz
    exact (div_eq_iff hz).mpr (sub_eq_zero.mp q)
  have a : T x i x = 0 := by
    have e := eq x
    rw [(h.pol z).sym,h.swap,(h.pol x).sym z i,kz i,zero_div] at e
    exact (div_eq_zero_iff.mp e.symm).resolve_right hh
  refine ⟨hh,p,a,?_,?_⟩
  · simpa only [eq] using w
  intro r hr y ky
  have g := (w y ky (unitV F r) (unitV F r)).1
  simp only [h.hol y r,eq] at g
  apply (mul_eq_zero.mp (show 2 * (T x i (unitV F r) / T x i j) * T y j (unitV F r) = 0
    from ?_)).resolve_left (mul_ne_zero odd (div_ne_zero hr hh))
  linear_combination -g

theorem shared (odd : (2:F) ≠ 0) (rich : Rich T) {x : V F n}
    (low : Low (T x)) (l : ∀ t, NullAt (T x) t → Low (T t))
    (i j : Fin n) (hh : T x (unitV F i) (unitV F j) ≠ 0) :
    Shared T x (unitV F i) (unitV F j) ∨ Shared T x (unitV F j) (unitV F i) := by
  have p := low i j hh
  obtain ⟨z,kz,hz⟩ := h.choose_z (fun t => h.hol t i) (fun t => h.hol t j) hh p
  rcases h.choose_side odd (fun t kt => l t kt i j) kz hz with s|s
  · exact Or.inl (h.shared_of_side odd rich (fun t kt => l t kt i j) (fun t => h.hol t i)
      (fun t => h.hol t j) hh p kz hz s)
  have hu := ((h.pol x).sym (unitV F j) (unitV F i)).trans_ne hh
  right
  apply h.shared_of_side odd rich (fun t kt => l t kt j i) (fun t => h.hol t j)
    (fun t => h.hol t i) hu (low j i hu) kz (((h.pol z).sym _ _).trans_ne hz)
  exact fun y ky e => s y ky (((h.pol y).sym _ _).trans e)

theorem quiet_equal {x i j : V F n} (s : Shared T x i j) (hj : ∀ t, T t j j = 0)
    {u v : V F n} (hu : Quiet T x j u) (hv : Quiet T x j v)
    (e : Tag T x i j u = Tag T x i j v) : T u = T v := by
  apply h.tag_equal s.2.2.2.1 s.1 s.2.1 hj e
  intro y ky
  rw [(h.pol y).sub,hu y ky,hv y ky,sub_self]
