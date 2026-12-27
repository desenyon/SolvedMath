module
public import L.Absolute
@[expose] public section
namespace Lag.Pack
open Finset
noncomputable section

def bill {R : Type} [CommRing R] (v : ℕ → R) (f : ℕ → ℤ) : R :=
  ∑ i ∈ range width, (f i : R) * v i

abbrev Family := ℕ → ℤ
def mixed (f g : Family) : Family :=
  fun k => ∑ i ∈ range width, ∑ j ∈ range width, if i+j=k then f i * g j else 0

def Supported (l : ℕ → Prop) (f : Family) : Prop := ∀ i, i < width → f i ≠ 0 → l i

structure Chart {R : Type} [CommRing R] (l : ℕ → Prop) (v : ℕ → R) : Prop where
  idx : ∀ i, l i → ∀ j, l j → i+j < width
  val : ∀ i, l i → ∀ j, l j → v (i+j) = v i * v j

variable {R : Type} [CommRing R] {l : ℕ → Prop} {f g : Family} {v : ℕ → R}

theorem bill_add (v : ℕ → R) (f g : Family) :
    bill v (f + g) = bill v f + bill v g := by simp [bill,add_mul,sum_add_distrib]

theorem bill_sub (v : ℕ → R) (f g : Family) :
    bill v (f - g) = bill v f - bill v g := by simp [bill,sub_mul,sum_sub_distrib]

theorem bill_mul (hv : Chart l v) (hf : Supported l f) (hg : Supported l g) :
    bill v (mixed f g) = bill v f * bill v g := by
  unfold bill mixed
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : f i = 0
  · simp [h]
  by_cases h' : g j = 0
  · simp [h']
  have h₁ := hf i (mem_range.mp hi) h
  have h₂ := hg j (mem_range.mp hj) h'
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (hv.idx _ h₁ _ h₂)),hv.val _ h₁ _ h₂]
  ring

theorem mass_add (f g : Family) : mass (f + g) ≤ mass f + mass g := by
  simp only [mass,←sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem mass_sub (f g : Family) : mass (f - g) ≤ mass f + mass g := by
  simp only [mass,←sum_add_distrib,Pi.sub_apply,sub_eq_add_neg]
  exact sum_le_sum fun i _ => by simpa using Int.natAbs_add_le (f i) (-g i)

theorem sum_abs {s : Finset ℕ} {f : Family} :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul (f g : Family) : mass (mixed f g) ≤ mass f * mass g := by
  unfold mass mixed
  refine (sum_le_sum fun k _ => sum_abs).trans ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  refine (sum_le_sum fun k _ => sum_abs).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases hk : i+j ∈ range width
  · simp [apply_ite Int.natAbs, hk, Int.natAbs_mul]
  · simp [apply_ite Int.natAbs, hk]

def gold (i : ℕ) : ℤ := (base:ℤ)^i

theorem gold_chart (hl : ∀ i, l i → ∀ j, l j → i+j < width) : Chart l gold :=
  ⟨hl,fun _ _ _ _ => pow_add _ _ _⟩

theorem chart_cast {K : ℕ} (h : mass f < K) :
    (chart K f : ℤ) = pad K + bill gold f := by
  rw [chart,pad_eq,bill]
  simp only [digits,row,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,←sum_add_distrib,
    gold,Int.cast_id]
  apply sum_congr rfl
  intro i hi
  have hv := (digit_bound (f:=f) (mem_range.mp hi)).trans_lt h
  rw [←add_mul]
  congr 1
  unfold up
  omega

end
end Lag.Pack
