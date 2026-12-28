module
public import N.Count

@[expose] public section
namespace Shift
open Finset Function

theorem split (m a b : ℕ) (p : 0 < m) (d : m ∣ a*b) :
    ∃ g h, 0 < g ∧ 0 < h ∧ m = h*g ∧ h ∣ a ∧ g ∣ b := by
  let g := m.gcd b
  have q : 0 < g := Nat.gcd_pos_of_pos_left b p
  have t : g ∣ m := Nat.gcd_dvd_left _ _
  have u : g ∣ b := Nat.gcd_dvd_right _ _
  refine ⟨g,m/g,q,Nat.div_pos (Nat.le_of_dvd p t) q,(Nat.div_mul_cancel t).symm,?_,u⟩
  apply (Nat.coprime_div_gcd_div_gcd q).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left q
  rw [Nat.mul_div_cancel' t,←Nat.mul_assoc,Nat.mul_div_cancel' u,Nat.mul_comm b]
  exact d

theorem regroup {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (s : α → Bool) (a : Fintype.card α = Fintype.card β * Fintype.card γ)
    (pos : 0 < Fintype.card γ)
    (d : Fintype.card γ ∣ (univ.filter fun x => s x).card) :
    ∃ (f : α ≃ β × γ) (t : β → Bool), ∀ x, s x = t (f x).1 := by
  classical
  let S := univ.filter fun x => s x
  obtain ⟨k,hk⟩ := d
  change S.card = _ at hk
  have u : k ≤ (univ : Finset β).card := by
    rw [card_univ]
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←hk,Nat.mul_comm,←a]
    exact card_le_univ _
  obtain ⟨U,_,b⟩ := exists_subset_card_eq u
  let p := fun x => s x = true
  let q := fun x : β × γ => x.1 ∈ U
  have c : Fintype.card {x // p x} = Fintype.card {x // q x} := by
    have eq : univ.filter q = U ×ˢ (univ : Finset γ) := by ext; simp [q]
    rw [Fintype.card_subtype,Fintype.card_subtype,eq,card_product,card_univ,b]
    exact hk.trans (Nat.mul_comm _ _)
  have n : Fintype.card {x // ¬p x} = Fintype.card {x // ¬q x} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,c,a,Fintype.card_prod]
  let f := Equiv.sumCongr (Fintype.equivOfCardEq c) (Fintype.equivOfCardEq n)
  refine ⟨((Equiv.sumCompl p).symm.trans f).trans (Equiv.sumCompl q),
    fun x => decide (x ∈ U),?_⟩
  intro x
  obtain ⟨z,rfl⟩ := (Equiv.sumCompl p).surjective x
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases z with
  | inl y =>
    have w := ((Fintype.equivOfCardEq c) y).property
    change _ ∈ U at w
    have v : s y = true := y.property
    simp [f,v,w]
  | inr y =>
    have w := ((Fintype.equivOfCardEq n) y).property
    change _ ∉ U at w
    have v : s y ≠ true := y.property
    simp [f,v,w]

variable {m g h : ℕ} [NeZero m] [NeZero g] [NeZero h]

omit [NeZero m] in
theorem arrange (e : m = h*g) (T : Types m)
    (a : h ∣ (marked (T false)).card) (b : g ∣ (marked (T true)).card) :
    ∃ (A B : I m ≃ Side g h) (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool),
      (∀ i, T false i = r (A i).1 (A i).2.2) ∧ (∀ j, T true j = c (B j).1 (B j).2.1) := by
  obtain ⟨x,r,p⟩ := regroup (β := Bool × ZMod g) (γ := ZMod h) (T false)
    (by simp [I,e,ZMod.card,mul_comm,mul_left_comm,mul_assoc])
    (by rw [ZMod.card];exact NeZero.pos h) (by rw [ZMod.card];exact a)
  obtain ⟨y,c,q⟩ := regroup (β := Bool × ZMod h) (γ := ZMod g) (T true)
    (by simp [I,e,ZMod.card,mul_assoc])
    (by rw [ZMod.card];exact NeZero.pos g) (by rw [ZMod.card];exact b)
  refine ⟨(x.trans (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ _)),y.trans (Equiv.prodAssoc _ _ _),
    fun i j => r (i,j),fun i j => c (i,j),p,q⟩
