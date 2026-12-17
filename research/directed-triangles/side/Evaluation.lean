import Chart

/-! A form evaluates by summing the same incidence coefficient over
all vertices of L having a given word. There is no assumption on
the number of such vertices or on the size of their weights. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ} {g : Diagram}

namespace Problem
variable (b : Problem r x y p q a g)

def value (f : Form) : ℤ :=
  a * f .gain + lossU r p a x y * f .loss +
  (∑ j : K, p (b.atV j) * f (.upper j)) +
  ∑ i ∈ incoming r x, p i * f (.lower (b.word i))

def Holds (f : Form) := b.value f ≤ 0

@[simp] theorem val_add (f h : Form) : b.value (f + h) = b.value f + b.value h := by
  simp only [value,Pi.add_apply,mul_add,sum_add_distrib]
  ring

@[simp] theorem val_sub (f h : Form) : b.value (f - h) = b.value f - b.value h := by
  simp only [value,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

@[simp] theorem val_neg (f : Form) : b.value (-f) = -b.value f := by
  simp only [value,Pi.neg_apply,mul_neg,sum_neg_distrib]
  ring

@[simp] theorem val_times (n : ℤ) (f : Form) : b.value (times n f) = n*b.value f := by
  have eq (m j : ℤ) : m*(n*j) = n*(m*j) := mul_left_comm _ _ _
  simp only [value,times,mul_add,mul_sum,eq]

@[simp] theorem val_gain : b.value gain = a := by simp [value,gain]
@[simp] theorem val_loss : b.value loss = lossU r p a x y := by simp [value,loss]

@[simp] theorem val_excess : b.value excess = excessL r p a x := by
  have e := (b.one.arithmetic b.pack b.lev).1
  simp [excess,e]

@[simp] theorem val_units (m : Mask) : b.value (units m) = weight p (b.targets m) := by
  unfold value weight Chart.targets
  rw [sum_image b.inj.injOn,sum_filter]
  simp [units,mul_ite]

def group (f : Word → Bool) := (incoming r x).filter fun i => f (b.word i) = true

@[simp] theorem val_region (f : Word → Bool) : b.value (region f) = weight p (b.group f) := by
  unfold value weight group
  rw [sum_filter]
  simp [region,mul_ite]

theorem combine {f h : Form} (u : b.Holds f) (v : b.Holds h) : b.Holds (f+h) := by
  unfold Holds at *
  rw [val_add]
  omega

theorem mul {f : Form} (n : ℕ) (u : b.Holds f) : b.Holds (times n f) := by
  unfold Holds at *
  rw [val_times]
  exact mul_nonpos_of_nonneg_of_nonpos (by omega) u

theorem impossible {f : Form} (u : b.Holds f) (check : passes g f = true) : False := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,every_iff,allWords_iff] at check
  obtain ⟨⟨⟨ga,lo⟩,up⟩,low⟩ := check
  have h1 := mul_pos b.lev.pos ga
  have h2 := mul_nonneg (b.one.arithmetic b.pack b.lev).2.1 lo
  have h3 : 0 ≤ ∑ j : K, p (b.atV j) * f (.upper j) :=
    sum_nonneg fun j _ => mul_nonneg (b.lev.left _).le (up j)
  have h4 : 0 ≤ ∑ i ∈ incoming r x, p i * f (.lower (b.word i)) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (b.lev.left _).le
    have h := low (b.word i)
    rw [b.legal_word b.pack.oriented b.pack.free i] at h
    simpa using h
  unfold Holds value at u
  omega

end Problem
end
end Triangle.Strict.Five
