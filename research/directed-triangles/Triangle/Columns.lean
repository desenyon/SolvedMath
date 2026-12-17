import Triangle.Balance
/-! A column is single or double according to the number of cycle vertices
pointing to it. Exactly d columns are double. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}
  {a b c e x y : V} {H : Finset V}

open scoped Classical in
def bit (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

theorem total (S : Finset V) : ∑ x, bit S x = (S.card : ℤ) := by
  classical
  unfold bit
  rw [← sum_filter]
  simp

theorem bit_first (r : V → V → Prop) (a x : V) :
    bit (firstNeighbors r a) x = mark r a x := by
  by_cases h : r a x
  · simp [bit,mark,h,mem_firstNeighbors.mpr h]
  · have hn : x ∉ firstNeighbors r a := fun hx => h (mem_firstNeighbors.mp hx)
    simp [bit,mark,h,hn]

theorem total_mark (r : V → V → Prop) (a : V) :
    ∑ x, mark r a x = ((firstNeighbors r a).card : ℤ) := by
  simp_rw [← bit_first, total]

theorem total_blank (r : V → V → Prop) (a : V) :
    ∑ x, blank r a x = ((neutral r a).card : ℤ) := total _

theorem bounds (r : V → V → Prop) (a x : V) :
    0 ≤ mark r a x ∧ 0 ≤ blank r a x ∧ mark r a x + blank r a x ≤ 1 := by
  unfold mark blank
  split
  · rename_i h
    simp [h]
  · split <;> decide

omit [Fintype V] in
theorem marked : mark r a x = 1 ↔ r a x := by simp [mark]
omit [Fintype V] in
theorem missed : mark r a x = 0 ↔ ¬r a x := by simp [mark]

theorem step (hr : IsOriented r) (ht : ¬HasTriangle r) (h : r a b) (x : V) :
    mark r b x ≤ mark r a x + blank r a x := by
  have := bounds r a x
  by_cases hx : r b x
  · rw [marked.mpr hx]
    rcases two_steps hr ht h hx with h₁ | h₁
    · rw [marked.mpr h₁]; omega
    · have : blank r a x = 1 := by simp [blank,h₁]
      omega
  rw [missed.mpr hx]
  omega

def Row (r : V → V → Prop) (d : ℕ) (v : V) : Prop :=
  (firstNeighbors r v).card = d ∧ (neutral r v).card = d

structure Frame (r : V → V → Prop) (d : ℕ) (a b c e : V) (H : Finset V) : Prop where
  hr : IsOriented r
  ht : ¬ HasTriangle r
  cycle : Cycle r a b c e
  mindeg : ∀ x, d ≤ (firstNeighbors r x).card
  ra : Row r d a
  rb : Row r d b
  rc : Row r d c
  re : Row r d e
  size : H.card = d
  pos : 0 < d
  cols : ∀ x, mark r a x + mark r b x + mark r c x + mark r e x = 1 + bit H x ∧
    blank r a x + blank r b x + blank r c x + blank r e x = 1 + bit H x

theorem make_frame [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hn : Fintype.card V = 3*d) (ho : ∀ x, d ≤ (firstNeighbors r x).card)
    (hi : ∀ x, d ≤ (incoming r x).card + 1)
    (hp : ∀ x, ∃ v, r v x ∧ (firstNeighbors r v).card = d ∧ (incoming r v).card + 1 = d)
    (hc : Cycle r a b c e)
    (hl : ∀ v, Tight r v ↔ v = a ∨ v = b ∨ v = c ∨ v = e) :
    ∃ H, Frame r d a b c e H := by
  classical
  have hb (v : V) : (neutral r v).card ≤ (firstNeighbors r v).card := by
    have := partition hr v
    have hi' := hi v
    have ho' := ho v
    omega
  have hall (v : V) := (hl v).mp
  have hrow (v : V) (h : v = a ∨ v = b ∨ v = c ∨ v = e) : Row r d v := by
    have hv := (hl v).mpr h
    unfold Tight at hv
    have hx := partition hr v
    have hh := hi v
    have ho' := ho v
    exact ⟨by omega,by omega⟩
  have ra := hrow a (by simp)
  have rb := hrow b (by simp)
  have rc := hrow c (by simp)
  have re := hrow e (by simp)
  let count := fun x => mark r a x + mark r b x + mark r c x + mark r e x
  let H := univ.filter fun x => count x = 2
  have col (x : V) : count x = 1 + bit H x ∧
      blank r a x + blank r b x + blank r c x + blank r e x = 1 + bit H x := by
    have hx := balances hr ht hb hc hall x
    have ha := bounds r a x
    have hb' := bounds r b x
    have hc' := bounds r c x
    have he := bounds r e x
    have hpos : 1 ≤ count x := by
      obtain ⟨v,hv,hout,hin⟩ := hp x
      have hpart := partition hr v
      have hh := marked.mpr hv
      rcases (hl v).mp (by unfold Tight; omega) with h | h | h | h <;>
        rw [h] at hh <;> unfold count <;> omega
    simp only [bit,H,mem_filter,mem_univ,true_and]
    unfold count at *
    split <;> constructor <;> omega
  have heq := sum_congr (s₁ := univ) rfl (fun x _ => (col x).1)
  simp only [count,sum_add_distrib,total_mark,ra.1,rb.1,rc.1,re.1,total,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at heq
  have := Fintype.card_pos (α := V)
  exact ⟨H,hr,ht,hc,ho,ra,rb,rc,re,by omega,by omega,col⟩

end
end Triangle
