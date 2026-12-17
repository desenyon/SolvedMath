import Tiers.Cycle

/-! The old four-cycle counting proof only needs balance on the four
selected rows. It does not require that they be the only tight rows. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S : Finset V} {q : V → ℤ}
  {d : ℕ} {a b c e : V}

theorem cycle_balance [DecidableEq V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (h : Cycle r a b c e) (hc : Charges r S q) (he : S = {a,b,c,e}) (x : V) :
    mark r a x + mark r b x + mark r c x + mark r e x =
    blank r a x + blank r b x + blank r c x + blank r e x := by
  have hab := different hr h.ab
  have hbc := different hr h.bc
  have hce := different hr h.ce
  have hae := (different hr h.ea).symm
  have hac := apart hr h.ab h.bc
  have hbe := apart hr h.bc h.ce
  have col (v : V) := hc.column v
  simp only [he,sum_insert,mem_insert,mem_singleton,hab,hac,hae,hbc,hbe,hce,
    or_self,not_false_eq_true,sum_singleton] at col
  obtain ⟨aa,ab,ac,ae⟩ := h.entries hr ht
  obtain ⟨bb,bc,be,ba⟩ := h.rotate.entries hr ht
  obtain ⟨cc,ce,ca,cb⟩ := h.rotate.rotate.entries hr ht
  obtain ⟨ee,ea,eb,ec⟩ := h.rotate.rotate.rotate.entries hr ht
  have h₁ := col a
  have h₂ := col b
  have h₃ := col c
  simp only [aa,ab,ac,ba,bb,bc,ca,cb,cc,ea,eb,ec,mul_zero,mul_one,mul_neg_one] at h₁ h₂ h₃
  have hh := col x
  rw [show q b = q a by omega,show q c = q a by omega,show q e = q a by omega,
    ← mul_add,← mul_add,← mul_add] at hh
  have := (mul_eq_zero.mp hh).resolve_left (hc.pos a (by simp [he])).ne'
  unfold entry at this
  omega

theorem cycle_contradiction [Nonempty V] [DecidableEq V]
    (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V = 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hc : Cycle r a b c e) (hs : S = {a,b,c,e})
    (hq : Charges r S q) (hp : ∀ x, ∃ v ∈ S, r v x) (hrow : ∀ v ∈ S, Row r d v) :
    False := by
  have ra := hrow a (by simp [hs])
  have rb := hrow b (by simp [hs])
  have rc := hrow c (by simp [hs])
  have re := hrow e (by simp [hs])
  let count := fun x => mark r a x + mark r b x + mark r c x + mark r e x
  let H := univ.filter fun x => count x = 2
  have col (x : V) : count x = 1 + bit H x ∧
      blank r a x + blank r b x + blank r c x + blank r e x = 1 + bit H x := by
    have hx := cycle_balance hr ht hc hq hs x
    have ha := bounds r a x
    have hb := bounds r b x
    have hc' := bounds r c x
    have he := bounds r e x
    have hpos : 1 ≤ count x := by
      obtain ⟨v,hv,hvx⟩ := hp x
      have hh := marked.mpr hvx
      simp only [hs,mem_insert,mem_singleton] at hv
      rcases hv with h | h | h | h <;> rw [h] at hh <;> unfold count <;> omega
    simp only [bit,H,mem_filter,mem_univ,true_and]
    unfold count at *
    split <;> constructor <;> omega
  have heq := sum_congr (s₁ := univ) rfl (fun x _ => (col x).1)
  simp only [count,sum_add_distrib,total_mark,ra.1,rb.1,rc.1,re.1,total,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at heq
  have := Fintype.card_pos (α := V)
  exact Frame.impossible (show Frame r d a b c e H from
    ⟨hr,ht,hc,ho,ra,rb,rc,re,by omega,by omega,col⟩)

end
end Triangle
