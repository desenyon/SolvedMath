import Independent.Extend

/-! The common successor splits a balanced support into two classes.
Two integer tests rule out a common predecessor of the exceptional set. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T K : Finset V} {z p : V}

def IndependentSet (r : V → V → Prop) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ¬ r x y

def SplitAt (r : V → V → Prop) (T K : Finset V) (z : V) :=
  ∀ u ∈ T, u ∉ K → entry r u z = -1

/-- A support vertex outside K cannot send to every member of K.
Otherwise the two-step path back from z forces a neutral column w
on K, which must be a successor at every other support vertex. -/
theorem Balanced.misses (h : Balanced r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hf : Filled r K z) (hz : Receives r K z) (hs : SplitAt r T K z)
    {u : V} (hu : u ∈ T) (hku : u ∉ K) : ¬ Feeds r K u := by
  intro hfeeds
  have he := hs u hu hku
  obtain ⟨w,hzw,hwu⟩ := hf u hfeeds (mem_neutral.mp (entry_minus.mp he)).2.1
  have hw (x : V) (hx : x ∈ K) : entry r x w = -1 :=
    entry_minus.mpr (mem_neutral.mpr ⟨(apart hr (hz x hx) hzw).symm,
      fun hxw => ht ⟨u,x,w,hfeeds x hx,hxw,hwu⟩,
      fun hwx => ht ⟨x,z,w,hz x hx,hzw,hwx⟩⟩)
  have hnn (v : V) (hv : v ∈ T) :
      0 ≤ score r v (atom z (-1) + atom w (-1)) := by
    rw [score_add,score_atom,score_atom]
    by_cases hk : v ∈ K
    · rw [hw v hk,entry_one.mpr (hz v hk)]
      decide
    rw [hs v hv hk]
    have := entry_limits r v w
    omega
  have hh := h.equal _ hnn u hu
  rw [score_add,score_atom,score_atom,he] at hh
  exact hr.asymmetric (entry_one.mp (by omega : entry r u w = 1)) hwu

theorem score_sum_atoms (r : V → V → Prop) (u : V) (K : Finset V) :
    score r u (fun w => ∑ x ∈ K, atom x (-1) w) = -(∑ x ∈ K, entry r u x) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [score]
  | @insert a K ha ih =>
    have he : (fun w => ∑ x ∈ insert a K, atom x (-1) w) =
        atom a (-1) + fun w => ∑ x ∈ K, atom x (-1) w := by
      funext w
      simp [ha]
    rw [he,score_add,score_atom,ih,sum_insert ha]
    omega

theorem independent_score (hr : IsOriented r) (hk : IndependentSet r K)
    {u : V} (hu : u ∈ K) : (∑ x ∈ K, entry r u x) = 1 - K.card := by
  classical
  have he : entry r u u = 0 := by simp [entry,mark,blank,hr.loopless]
  have h' (x : V) (hx : x ∈ K.erase u) : entry r u x = -1 := by
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    exact entry_minus.mpr (mem_neutral.mpr ⟨hne,hk u hu x hx',hk x hx' u hu⟩)
  rw [← sum_erase_add K (entry r u) hu,he,sum_congr rfl h',sum_const,nsmul_eq_mul]
  have := card_erase_add_one hu
  omega

/-- Each support vertex outside K must receive an arc from K.
Otherwise its missing target contributes -1 and the test is strict. -/
theorem Balanced.received (h : Balanced r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hf : Filled r K z) (hz : Receives r K z) (hs : SplitAt r T K z)
    (hk : IndependentSet r K) {u : V} (hu : u ∈ T) (hku : u ∉ K) :
    ∃ x ∈ K, r x u := by
  classical
  let w := atom z (1 - (K.card : ℤ)) + fun v => ∑ x ∈ K, atom x (-1) v
  have hw (v : V) : score r v w =
      (1 - (K.card : ℤ)) * entry r v z - ∑ x ∈ K, entry r v x := by
    unfold w
    rw [score_add,score_atom,score_sum_atoms]
    omega
  have hmissing (v : V) (hv : v ∈ T) (hne : v ∉ K) : ∃ a ∈ K, ¬ r v a := by
    by_contra hh
    exact h.misses hr ht hf hz hs hv hne fun a ha => by
      by_contra hno
      exact hh ⟨a,ha,hno⟩
  have hupper (v : V) (X : Finset V) : (∑ x ∈ X, entry r v x) ≤ (X.card : ℤ) := by
    simpa using sum_le_sum (s := X) fun x _ => (entry_limits r v x).2
  have hnn (v : V) (hv : v ∈ T) : 0 ≤ score r v w := by
    rw [hw]
    by_cases hv' : v ∈ K
    · rw [independent_score hr hk hv',entry_one.mpr (hz v hv')]
      omega
    obtain ⟨a,ha,hva⟩ := hmissing v hv hv'
    rw [hs v hv hv',← sum_erase_add K (entry r v) ha]
    have := card_erase_add_one ha
    have := hupper v (K.erase a)
    have := entry_limits r v a
    have : entry r v a ≠ 1 := fun he => hva (entry_one.mp he)
    omega
  by_contra hno
  obtain ⟨a,ha,hua⟩ := hmissing u hu hku
  have he := h.equal w hnn u hu
  have hneu : entry r u a = -1 :=
    entry_minus.mpr (mem_neutral.mpr ⟨fun e => hku (e ▸ ha),hua,fun h => hno ⟨a,ha,h⟩⟩)
  rw [hw,hs u hu hku,← sum_erase_add K (entry r u) ha,hneu] at he
  have := card_erase_add_one ha
  have := hupper u (K.erase a)
  omega

end
end Triangle
