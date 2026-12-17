import Dual

/-! For a fixed pivot and a real parameter k, retain the variation
cost and give weights 1, 2, 2k−2 to the pivot, lower and projected laws. -/
open Finset
namespace Frankl.Joint
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {k : ℝ}

def first (r : X → Finset V) (x : V) (k : ℝ) (w : X → ℝ) (a : V) :=
  freq r w x + 2 * freq r w a - k*size w - variation r w x

def second (r : X → Finset V) (k : ℝ) (w : X → ℝ) (b : V) :=
  (2*k-2)*freq r w b

abbrev leftRows (r : X → Finset V) (x : V) := lowerRow r x
abbrev rightRows (r : X → Finset V) (x : V) := traceRow r (kept r x)

def Meets (r : X → Finset V) (x : V) (k : ℝ) (p q : V → ℝ) (w : X → ℝ) :=
  k * size w + variation r w x ≤
    freq r w x + 2*mean (ground (leftRows r x)) p (freq r w) +
      (2*k-2)*mean (ground (rightRows r x)) q (freq r w)

def Possible (r : X → Finset V) (x : V) (k : ℝ) : Prop :=
  ∃ p q, Common (leftRows r x) p ∧ Common (rightRows r x) q ∧
    ∀ w, Mass r w → Meets r x k p q w

theorem affine {u v : X → ℝ} {a b : ℝ} (t : Table r) (m : Mass r u) (n : Mass r v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : V) (k : ℝ) (z : V × V) :
    both (first r x k (layer (layer (fun _ => 0) u a) v b))
         (second r k (layer (layer (fun _ => 0) u a) v b)) z =
    a * both (first r x k u) (second r k u) z + b * both (first r x k v) (second r k v) z := by
  have e : Mass r (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have q : variation r (fun _ => 0) x = 0 :=
    le_antisymm ((variation_le e x).trans (by simp [freq])) (variation_nonneg _ _ _)
  unfold both first second
  rw [t.layer_variation (e.add_layer m ha) n hb,t.layer_variation e m ha,q]
  have h (i : V) : freq r (fun _ => 0) i = 0 := by simp [freq]
  have f : size (fun _ : X => (0:ℝ)) = 0 := by simp [size]
  simp only [layer_freq,layer_size,h,f]
  ring

theorem target_cone (t : Table r) (x : V) (k : ℝ) :
    ConeOfTests (Mass r) (fun w => both (first r x k w) (second r k w)) := by
  intro u v hu hv a b ha hb
  have e : Mass r (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  exact ⟨_,(e.add_layer hu ha.le).add_layer hv hb.le,affine t hu hv ha.le hb.le x k⟩

theorem target_zero (r : X → Finset V) (x : V) (k : ℝ) :
    ∃ w, Mass r w ∧ (∀ i, first r x k w i = 0) ∧ (∀ j, second r k w j = 0) := by
  have e : Mass r (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have q : variation r (fun _ => 0) x = 0 :=
    le_antisymm ((variation_le e x).trans (by simp [freq])) (variation_nonneg _ _ _)
  refine ⟨_,e,?_⟩
  simp [first,second,q,freq,size]

theorem meets_iff {p q : V → ℝ} (c : Law (leftRows r x) p) :
    Meets r x k p q w ↔
    0 ≤ mean (ground (leftRows r x)) p (first r x k w) +
      mean (ground (rightRows r x)) q (second r k w) := by
  have a : mean (ground (leftRows r x)) p (first r x k w) =
      freq r w x + 2 * mean (ground (leftRows r x)) p (freq r w) -
        k*size w - variation r w x := by
    simp only [mean,first,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      mul_left_comm (p _) 2,← sum_mul,c.norm,one_mul,← mul_sum]
  have b : mean (ground (rightRows r x)) q (second r k w) =
      (2*k-2)*mean (ground (rightRows r x)) q (freq r w) := by
    simp only [mean,second,mul_left_comm (q _) (2*k-2),← mul_sum]
  rw [a,b]
  unfold Meets
  constructor <;> intro l <;> linarith only [l]
end
end Frankl.Joint
