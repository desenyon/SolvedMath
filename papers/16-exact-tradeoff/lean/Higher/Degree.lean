module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Higher
open Finset

abbrev Mass (A : Type) := (A → ℤ) → ℤ

/-- Integer polynomials of bounded total degree in the statistics of a word. -/
inductive Low {A : Type} : ℕ → (Mass A → ℤ) → Prop
  | const (n : ℕ) (c : ℤ) : Low n (fun _ => c)
  | add {n p q} : Low n p → Low n q → Low n (fun x => p x + q x)
  | scale {n p} (c : ℤ) : Low n p → Low n (fun x => c * p x)
  | step {n p} (f : A → ℤ) : Low n p → Low (n+1) (fun x => x f * p x)

variable {A I : Type} {n : ℕ} {p q : Mass A → ℤ}

theorem Low.raise (h : Low n p) : Low (n+1) p := by
  induction h with
  | const => exact .const _ _
  | add _ _ ha hb => exact .add ha hb
  | scale _ _ ha => exact .scale _ ha
  | step _ _ ha => exact .step _ ha

theorem Low.mono (h : Low n p) {m} (hm : n ≤ m) : Low m p := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem Low.sub (h : Low n p) (k : Low n q) : Low n (fun x => p x - q x) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem Low.sum (s : Finset I) (f : I → Mass A → ℤ) (h : ∀ i ∈ s, Low n (f i)) :
    Low n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (A:=A) n 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Low.modular (h : Low n p) {x y : Mass A} {a : ℤ}
    (hxy : ∀ f, x f ≡ y f [ZMOD a]) : p x ≡ p y [ZMOD a] := by
  induction h with
  | const => exact .refl _
  | add _ _ ha hb => exact ha.add hb
  | scale _ _ ha => exact ha.mul_left _
  | step f _ ha => exact (hxy f).mul ha

theorem Low.translate (h : Low n p) (b : Mass A) : Low n (fun x => p (x+b)) := by
  induction h with
  | const => exact .const _ _
  | add _ _ ha hb => exact .add ha hb
  | scale _ _ ha => exact .scale _ ha
  | step f _ ha =>
    simp only [Pi.add_apply,add_mul]
    exact .add (.step f ha) (.scale _ ha.raise)

theorem Low.flat (h : Low n p) (hn : n = 0) (x y : Mass A) : p x = p y := by
  induction h with
  | const => rfl
  | add _ _ ha hb => simp only [ha hn,hb hn]
  | scale _ _ ha => simp only [ha hn]
  | step => contradiction

theorem Low.diff (h : Low n p) (b : Mass A) :
    Low (n-1) (fun x => p (x+b) - p x) := by
  induction h with
  | const => simp only [sub_self];exact .const _ _
  | add _ _ ha hb =>
    conv => arg 2;ext x;rw [add_sub_add_comm]
    exact .add ha hb
  | scale _ _ ha =>
    simp only [← mul_sub]
    exact .scale _ ha
  | @step n p f hp ih =>
    simp only [Nat.add_sub_cancel,Pi.add_apply]
    have he : (fun x => (x f+b f)*p (x+b)-x f*p x) =
        (fun x => x f*(p (x+b)-p x)+b f*p (x+b)) := by ext;ring
    rw [he]
    refine .add ?_ (.scale _ (hp.translate b))
    cases n with
    | succ k => exact .step _ ih
    | zero =>
      have eq (x) := hp.flat rfl (x+b) x
      simp only [eq,sub_self,mul_zero]
      exact .const _ _

/-- Interpolation from arbitrarily repeated steps, allowing integer extrapolation. -/
theorem Low.extend (h : Low n p) (v : I → Mass A)
    (hz : ∀ l : List I, l.length ≤ n → p (l.map v).sum = 0)
    {z} (hz' : z ∈ AddSubgroup.closure (Set.range v)) : p z = 0 := by
  have h0 : p 0 = 0 := by simpa using hz [] (by simp)
  induction n generalizing p z with
  | zero => exact (h.flat rfl z 0).trans h0
  | succ n ih =>
    let H := AddSubgroup.closure (Set.range v)
    have inv (a : Mass A) (ha : a ∈ H) : ∀ x ∈ H, p (x+a) = p x := by
      induction ha using AddSubgroup.closure_induction with
      | mem b hb =>
        obtain ⟨i,rfl⟩ := hb
        intro x hx
        have hv : ∀ l : List I, l.length ≤ n →
            p ((l.map v).sum+v i) - p (l.map v).sum = 0 := by
          intro l hl
          rw [add_comm, hz l (by omega)]
          simpa using hz (i::l) (by simpa)
        apply sub_eq_zero.mp
        exact ih (h.diff (v i)) hv hx (by simpa using hv [] (by simp))
      | zero => simp
      | add a b ha hb ia ib =>
        intro x hx
        rw [← add_assoc,ib _ (H.add_mem hx ha),ia _ hx]
      | neg a ha ia =>
        intro x hx
        exact (by simpa using (ia _ (H.add_mem hx (H.neg_mem ha))).symm)
    simpa [h0] using inv z hz' 0 H.zero_mem

end Higher
