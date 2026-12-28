module
public import E.Spread

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

theorem shift_cover {I : Type} [Fintype I] [Nonempty I] (p q : V F n → Prop)
    (d : I → V F n) (cover : ∀ y, p y → ∃ i, q (y + d i)) :
    av (fun y => ind (p y)) ≤ size I * av (fun y => ind (q y)) := by
  have a (y : V F n) : ind (p y) ≤ size I * av (fun i => ind (q (y + d i))) := by
    rw [av,mul_div_cancel₀ _ (size_pos I).ne']
    by_cases h : p y
    · obtain ⟨i,u⟩ := cover y h
      exact (ind_mono (fun _ => u)).trans
        (single_le_sum (f:=fun j => ind (q (y+d j))) (fun _ _ => ind_nonneg _) (mem_univ i))
    rw [no h]
    exact sum_nonneg fun _ _ => ind_nonneg _
  have b (i : I) : av (fun y => ind (q (y+d i))) = av (fun y => ind (q y)) :=
    (av_via (Equiv.addRight (d i)) (fun y => ind (q y))).symm
  apply (av_le a).trans
  rw [av_mul,av_swap,av_eq b,av_const]

def kernel (B : Form F n) := av (fun y => ind (NullAt B y))

namespace Cubic
variable {T : Cube F n} (h : Cubic T)
include h

theorem force_tag {I : Type} [DecidableEq I] [Fintype I] {x z : V F n}
    (k : NullAt (T x) z) (f g : I → V F n) (Q : V F n → Prop)
    (test : ∀ y, (∀ i, T y (f i) (g i) = T z (f i) (g i)) → Q y) :
    kernel (T x) ≤ size (I → F) * av (fun y => ind (NullAt (T x) y ∧ Q y)) := by
  let tag := fun (y : V F n) (i : I) => T y (f i) (g i)
  have ex (t : I → F) : ∃ r, (∃ v, NullAt (T x) v ∧ tag v=t) → NullAt (T x) r ∧ tag r=t := by
    by_cases a : ∃ v, NullAt (T x) v ∧ tag v=t
    · exact ⟨a.choose,fun _ => a.choose_spec⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose r hr using ex
  apply shift_cover _ _ (fun t => z-r t)
  intro y ky
  obtain ⟨kr,et⟩ := hr (tag y) ⟨y,ky,rfl⟩
  refine ⟨tag y,h.ker_plus ky (h.ker_sub k kr),test _ ?_⟩
  intro i
  rw [h.plus,h.sub,show T (r (tag y)) (f i) (g i) = T y (f i) (g i) from congrFun et i]
  ring

theorem force_high {x z : V F n} (k : NullAt (T x) z) (bad : ¬Low (T z)) :
    kernel (T x) ≤ size F ^ 6 *
      av (fun y => ind (NullAt (T x) y ∧ ¬Low (T y))) := by
  unfold Low Pivot at bad
  push Not at bad
  obtain ⟨r,s,hp,v,w,he⟩ := bad
  let i := unitV F r
  let j := unitV F s
  let f : Fin 6 → V F n := ![i,v,i,j,i,j]
  let g : Fin 6 → V F n := ![j,w,v,w,w,v]
  rw [← show size (Fin 6 → F) = size F ^ 6 by simp [size]]
  apply h.force_tag k f g
  intro y e l
  have e0 : T y i j = T z i j := e 0
  have e1 : T y v w = T z v w := e 1
  have e2 : T y i v = T z i v := e 2
  have e3 : T y j w = T z j w := e 3
  have e4 : T y i w = T z i w := e 4
  have e5 : T y j v = T z j v := e 5
  apply he
  change T z i j * _ = T z i v * T z j w + T z i w * T z j v
  rw [← e0,← e1,← e2,← e3,← e4,← e5]
  exact l r s (e0.trans_ne hp) v w

theorem force_signal {x j u : V F n} (a : ¬Quiet T x j u) :
    kernel (T x) ≤ 2 * av (fun y => ind (NullAt (T x) y ∧ T y j u ≠ 0)) := by
  unfold Quiet at a
  push Not at a
  obtain ⟨z,kz,b⟩ := a
  rw [← show size Bool = 2 by simp [size]]
  apply shift_cover _ _ (fun t => if t then z else 0)
  intro y ky
  by_cases e : T y j u = 0
  · refine ⟨true,h.ker_plus ky kz,?_⟩
    simpa only [ite_true,h.plus,e,zero_add] using b
  exact ⟨false, by simpa using And.intro ky e⟩
