module
public import K.Kernel
public import K.Interpolation
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder

def mark (i : J) : ℤ := if i = 0 ∨ i = 2 then 1 else 0
def qz : Z 4 4 := diagonal mark
def cz : Tensor ℤ 4 := fun a b i j => qz i a * qz j b
def dz : Tensor ℤ 4 := fun a b i j =>
  if a = b ∧ i = j then (if i = a then 1 - mark i else 0) else 0

def dc (s : ℂ) : Sq 4 := diagonal (fun i => s * (1 - (mark i:ℂ)))
def base (s : ℂ) := A + send (dc s)
def Q := cm qz

theorem dc_nn {s : ℂ} (hs : 0 ≤ s) (i j : J) : 0 ≤ dc s i j := by
  by_cases e : i = j
  · subst j
    simp [dc,mark]
    split <;> simp [hs]
  · simp [dc,e]

theorem base_good {s : ℂ} (hs : 0 ≤ s) : Hered (base s) := send_good A_good (dc_nn hs)

theorem base_pos {s : ℂ} (hs : 0 ≤ s) : Positive (base s) :=
  fun X h => (A_pos X h).add (send_pos (dc_nn hs) X h)

theorem base_entry (s : ℂ) (a b i j : J) :
    coeff (base s) a b i j = (az a b i j : ℂ) + s * dz a b i j := by
  change coeff A a b i j + coeff (send (dc s)) a b i j = _
  rw [A_entry,send_entry]
  by_cases e : i = a <;> by_cases f : a = b ∧ i = j <;> simp [dz,dc,f,e,diagonal_apply]

theorem Q_entry (a b i j : J) : coeff (sand Q) a b i j = (cz a b i j:ℂ) := by
  change (Q * single a b (1:ℂ) * Qᴴ) i j = _
  simp [Q,sand_single,cz]

def value (s x : ℂ) : ℂ :=
  (184 + 2*s^2) + (-40 + 12*s - 2*s^2)*x + (4 + 2*s^2)*x^2

def testZ (s x : ℤ) : Tensor ℤ 4 :=
  fun a b i j => az a b i j + s * dz a b i j + x * cz a b i j

set_option maxHeartbeats 6000000 in
theorem grid : ∀ a b : Fin 5, evalT (testZ a.val b.val) =
    (184 + 2*(a.val:ℤ)^2) + (-40 + 12*a.val - 2*(a.val:ℤ)^2)*b.val +
    (4 + 2*(a.val:ℤ)^2)*(b.val:ℤ)^2 := by decide +kernel

theorem at_nodes (i j : Fin 5) :
    gamma (family (coeff (base i.val)) (coeff (sand Q)) j.val) = value i.val j.val := by
  have he : family (coeff (base i.val)) (coeff (sand Q)) j.val =
      fun a b r u => (testZ i.val j.val a b r u:ℂ) := by
    funext a b r u
    simp [testZ,family,base_entry,Q_entry]
  rw [he,evalT_eq,grid]
  unfold value
  push_cast
  rfl

theorem one_line (i : Fin 5) (x : ℂ) :
    gamma (family (coeff (base i.val)) (coeff (sand Q)) x) = value i.val x :=
  five _ _ _ _ _ (at_nodes i) _

theorem formula (s x : ℂ) :
    gamma (family (coeff (base s)) (coeff (sand Q)) x) = value s x := by
  let L : Tensor ℂ 4 := fun a b i j => (az a b i j:ℂ) + x * cz a b i j
  let D : Tensor ℂ 4 := fun a b i j => (dz a b i j:ℂ)
  have h (u : ℂ) : family (coeff (base u)) (coeff (sand Q)) x = family L D u := by
    funext a b i j
    simp only [family,L,D,base_entry,Q_entry]
    ring
  have v (u : ℂ) : value u x =
      (184-40*x+4*x^2)+(12*x)*u+(2-2*x+2*x^2)*u^2 := by unfold value; ring
  rw [h,v]
  apply five
  intro i
  rw [←h,one_line,v]
end Shift
