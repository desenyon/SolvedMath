module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {I J : Type} [Fintype I] [Fintype J]

def avg (f : I → ℝ) := (∑ i, f i) / Fintype.card I

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_const [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a := by
  have h : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp [avg,mul_div_cancel_left₀ _ h.ne']

theorem avg_mul (a : ℝ) (f : I → ℝ) :
    avg (fun i => a * f i) = a * avg f := by
  simp [avg,← mul_sum,mul_div_assoc]

omit [Fintype J] in
theorem avg_sum (s : Finset J) (f : I → J → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg (fun i => f i j) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_lt {f g : I → ℝ} (h : ∀ i, f i ≤ g i) (hs : ∃ i, f i < g i) :
    avg f < avg g := by
  obtain ⟨i,hi⟩ := hs
  have : Nonempty I := ⟨i⟩
  exact div_lt_div_of_pos_right (sum_lt_sum (fun j _ => h j)
    ⟨i,mem_univ _,hi⟩) (by exact_mod_cast Fintype.card_pos (α := I))

theorem avg_equiv (e : I ≃ J) (f : I → ℝ) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    avg f = avg g := by
  unfold avg
  rw [Fintype.sum_equiv e f g h,Fintype.card_congr e]

theorem avg_perm [DecidableEq I] (σ : Perm I) (f : Perm I → ℝ) :
    avg (fun π => f (π * σ)) = avg f :=
  avg_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

theorem avg_comm (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

variable [LinearOrder I]

def tail (π : Perm I) (j : I) : Finset I := univ.filter fun l => π j ≤ π l
def mass (p : I → ℝ) (π : Perm I) (j : I) := ∑ l ∈ tail π j, p l

@[simp] theorem in_tail (π : Perm I) (j l : I) : l ∈ tail π j ↔ π j ≤ π l := by
  simp [tail]

theorem self_le_mass {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (π : Perm I) (j : I) :
    p j ≤ mass p π j :=
  single_le_sum (fun i _ => hp i) (by simp)

theorem mass_pos {p : I → ℝ} (hp : ∀ i, 0 < p i) (π : Perm I) (j : I) :
    0 < mass p π j := (hp j).trans_le (self_le_mass (fun i => (hp i).le) π j)

def U (x : I → ℝ) (j : I) := avg fun π : Perm I => log (mass (fun i => exp (x i)) π j)

theorem mass_exp_pos (x : I → ℝ) (π : Perm I) (j : I) :
    0 < mass (fun i => exp (x i)) π j := mass_pos (fun _ => exp_pos _) π j

end Best
