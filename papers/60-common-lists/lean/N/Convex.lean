module
public import N.Graph

@[expose] public section
namespace Paint
open Finset

def area (l : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range t, (2 * l j + 1)

theorem tangent {l : ℕ → ℕ} {D t u : ℕ}
    (inc : ∀ a b, a < b → b ≤ D → l a < l b) (ht : t ≤ D) (hu : u ≤ D)
    (ne : u ≠ t) : area l t + 2 * l t * u < area l u + 2 * l t * t := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h.le
    have hp : 0 < b := by omega
    have hh : (∑ j ∈ range b, (2*l (u+j)+1)) < ∑ _j ∈ range b, 2*l t := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne')
      intro j hj
      have := mem_range.mp hj
      have := inc (u+j) t (by omega) ht
      omega
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_comm b] at hh
    have he : area l t = area l u + ∑ j ∈ range b, (2*l (u+j)+1) := by
      rw [hb,area,area,sum_range_add]
    have hm : 2*l t*t = 2*l t*u + 2*l t*b := by rw [hb,mul_add]
    omega
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h.le
    have hp : 0 < b := by omega
    have hh : (∑ _j ∈ range b, 2*l t) < ∑ j ∈ range b, (2*l (t+j)+1) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne')
      intro j hj
      have := mem_range.mp hj
      by_cases e : j = 0
      · simp [e]
      have := inc t (t+j) (by omega) (by omega)
      omega
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_comm b] at hh
    have he : area l u = area l t + ∑ j ∈ range b, (2*l (t+j)+1) := by
      rw [hb,area,area,sum_range_add]
    have hm : 2*l t*u = 2*l t*t + 2*l t*b := by rw [hb,mul_add]
    omega

variable {α ι : Type} [Fintype ι]
abbrev State (ι α : Type) := ι → α → ℕ

def level (p : State ι α) (x : α) := ∑ i, p i x

def Fits (d : ι → ℕ) (p : State ι α) := ∀ i x, p i x ≤ d i

theorem limit {d : ι → ℕ} {p : State ι α} (h : Fits d p) (x : α) :
    level p x ≤ ∑ i, d i := sum_le_sum fun i _ => h i x

variable [Fintype α]

def energy (l : α → ℕ → ℕ) (p : State ι α) :=
  ∑ x, area (l x) (level p x)

def cap (n D B : ℕ) := n * (D * (2*B+1))

theorem upper {l : α → ℕ → ℕ} {d : ι → ℕ} {p : State ι α} {B : ℕ}
    (bound : ∀ x j, j ≤ ∑ i, d i → l x j ≤ B) (h : Fits d p) :
    energy l p ≤ cap (Fintype.card α) (∑ i, d i) B := by
  have ha (x : α) : area (l x) (level p x) ≤ (∑ i, d i) * (2*B+1) := by
    have he := limit h x
    calc
      _ ≤ ∑ _j ∈ range (level p x), (2*B+1) := by
        apply sum_le_sum
        intro j hj
        have := bound x j ((mem_range.mp hj).le.trans he)
        omega
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ he
  simpa [energy,cap] using sum_le_card_nsmul univ
    (fun x => area (l x) (level p x)) ((∑ i, d i) * (2*B+1)) (fun x _ => ha x)

end Paint
