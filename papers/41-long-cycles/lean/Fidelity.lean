module
public import LongCycles

@[expose] public section
noncomputable section
namespace Independent
open LongCycles Matrix Finset Real

variable {p : ℕ}

def positive (P : Matrix (Fin p ⊕ Bool) (Fin p ⊕ Bool) ℝ) : Prop :=
  P.IsSymm ∧ (∀ i j, 0 < P i j) ∧
    ∃ h : P.IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card ≤ 1

def edges (p r : ℕ) := (univ : Finset (Fin p × Fin p)).filter fun e =>
  e.1.val < e.2.val ∧ r+1 ≤ min (e.2.val-e.1.val) (p-(e.2.val-e.1.val))

def quotient (r : ℕ) (P : Matrix (Fin p ⊕ Bool) (Fin p ⊕ Bool) ℝ) :=
  ((P (.inr false) (.inr false))^(r+1) * (P (.inr true) (.inr true))^(r+1) *
    P (.inr false) (.inr true) * (∏ e ∈ edges p r, P (.inl e.1) (.inl e.2))) /
    (∏ i : Fin p, ∏ b : Bool, P (.inl i) (.inr b))

theorem positive_iff (P : Mat (Index p)) : positive P ↔ Lorentz P := by
  constructor
  · rintro ⟨_,he,h,hc⟩
    exact ⟨he,h,fun i j hi hj => card_le_one.mp hc i (mem_filter.mpr ⟨mem_univ i,hi⟩)
      j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩
  · rintro ⟨he,h,hc⟩
    refine ⟨?_,he,h,card_le_one.mpr ?_⟩
    · ext i j; simpa using h.apply i j
    · exact fun i hi j hj => hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

variable [NeZero p]

def pair (i : Fin p) : Fin p × Fin p :=
  if i.val < (i+jump p).val then (i,i+jump p) else (i+jump p,i)

theorem next_iff {r : ℕ} (hp : p = 2*r+3) (i j : Fin p) :
    i+jump p = j ↔ j.val = i.val+r+1 ∨ j.val+r+2 = i.val := by
  have h : (jump p).val = r+1 := by
    unfold jump
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Fin.ext_iff,Fin.val_add,h]
  by_cases h1 : i.val + (r+1) < p
  · rw [Nat.mod_eq_of_lt h1]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

theorem oriented {r : ℕ} (hp : p = 2*r+3) (i j : Fin p) :
    pair i = (i,j) ∧ j.val = i.val+r+1 ∨
      pair i = (j,i) ∧ j.val+r+2 = i.val ↔ i+jump p = j := by
  constructor
  · rintro (h|h) <;> rw [next_iff hp] <;> tauto
  · rintro rfl
    unfold pair
    have := (next_iff hp i (i+jump p)).mp rfl
    split <;> simp <;> omega

theorem edge_product {r : ℕ} (hp : p = 2*r+3) {P : Mat (Index p)} (hP : Lorentz P) :
    ∏ i, P (A i) (A (i+jump p)) = ∏ e ∈ edges p r, P (.inl e.1) (.inl e.2) := by
  have hr (i) := (oriented hp i (i+jump p)).mpr rfl
  apply prod_bij (fun i _ => pair i)
  · intro i _
    rcases hr i with ⟨h,ht⟩ | ⟨h,ht⟩ <;> rw [h] <;> simp [edges] <;> omega
  · intro i _ j _ hij
    rcases hr i with ⟨h,ht⟩ | ⟨h,ht⟩ <;> rcases hr j with ⟨g,gt⟩ | ⟨g,gt⟩ <;>
      rw [h,g,Prod.mk.injEq] at hij <;> simp only [Fin.ext_iff] at hij ⊢ <;> omega
  · rintro ⟨i,j⟩ hij
    simp [edges] at hij
    by_cases h : j.val = i.val+r+1
    · refine ⟨i,mem_univ _,?_⟩
      unfold pair
      rw [(next_iff hp i j).mpr (Or.inl h),ite_eq_left (by omega)]
    · refine ⟨j,mem_univ _,?_⟩
      unfold pair
      rw [(next_iff hp j i).mpr (Or.inr (by omega)),ite_eq_right (by omega)]
  · intro i _
    rcases hr i with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
    · rfl
    · exact hP.sym _ _

theorem quotient_eq {r : ℕ} (hp : p = 2*r+3) {P : Mat (Index p)} (hP : Lorentz P) :
    quotient r P = web P := by
  have hd : p/2 = r+1 := by omega
  rw [web,quotient,hd,mul_pow,edge_product hp hP]
  simp only [A,B,D,Fintype.prod_bool]
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem sharp_cycles (r : ℕ) (hr : 2 ≤ r) :
    IsLUB {x : ℝ | ∃ P : Matrix (Fin (2*r+3) ⊕ Bool) (Fin (2*r+3) ⊕ Bool) ℝ,
      positive P ∧ quotient r P = x} ((1+cos (π / ((2*r+3 : ℕ) : ℝ)))^(2*r+3)) := by
  have ho : Odd (2*r+3) := ⟨r+1,by omega⟩
  convert web_lub (p := 2*r+3) (by omega) ho using 1
  ext x
  simp only [Set.mem_ofPred_eq,positive_iff]
  exact exists_congr fun P => and_congr_right fun h => by rw [quotient_eq rfl h]
