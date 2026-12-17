import ExceptionCase.Reduction

/-! A two-vertex product inequality for exact second neighborhoods.
No triangle assumption is needed until converting it to a degree test. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → V → Prop} {d : ℕ}

/-- Independent copies preserve projection to the *exact* second neighborhood.
Two copies over the source cannot be joined by a directed walk of length two. -/
theorem exact_weighted (hr : IsOriented r) (w : V → ℕ) (hw : ∃ v, 0 < w v) :
    ∃ v, 0 < w v ∧ (∑ x ∈ firstNeighbors r v, w x) ≤
      ∑ x ∈ secondNeighbors r v, w x := by
  classical
  let B := (x : V) × Fin (w x)
  obtain ⟨a,ha⟩ := hw
  let : Nonempty B := ⟨⟨a,⟨0,ha⟩⟩⟩
  let b : B → B → Prop := fun p q => r p.1 q.1
  have hb : IsOriented b := IsOriented.of_asymmetric fun h => hr.asymmetric h
  obtain ⟨p,hp⟩ := exists_goodVertex b hb
  refine ⟨p.1,Nat.zero_lt_of_lt p.2.isLt,?_⟩
  let copies (s : Finset V) := s.sigma fun x => (univ : Finset (Fin (w x)))
  have hc (s : Finset V) : (copies s).card = ∑ x ∈ s, w x := by simp [copies,card_sigma]
  have h₁ : copies (firstNeighbors r p.1) ⊆ firstNeighbors b p := by
    intro q hq
    apply mem_firstNeighbors.mpr
    change r p.1 q.1
    exact mem_firstNeighbors.mp (mem_sigma.mp hq).1
  have h₂ : secondNeighbors b p ⊆ copies (secondNeighbors r p.1) := by
    intro q hq
    obtain ⟨_,hn,t,h₁,h₂⟩ := mem_secondNeighbors.mp hq
    apply mem_sigma.mpr
    exact ⟨mem_secondNeighbors.mpr ⟨(apart hr (x := p.1) (y := t.1) (z := q.1) h₁ h₂).symm,
      hn,t.1,h₁,h₂⟩,mem_univ _⟩
  rw [← hc,← hc]
  exact (card_le_card h₁).trans (hp.trans (card_le_card h₂))

private theorem round_down {o s t z k : ℕ} (hz : z < k)
    (h : t * (k*o) ≤ z * (k*s + 1)) : o*t ≤ s*z := by
  by_contra hn
  have h' := Nat.mul_le_mul_left k (show s*z+1 ≤ o*t by omega)
  rw [Nat.mul_add,Nat.mul_one] at h'
  rw [Nat.mul_add,Nat.mul_one] at h
  have he : t*(k*o) = k*(o*t) := by rw [Nat.mul_comm t, Nat.mul_assoc]
  have hf : z*(k*s) = k*(s*z) := by rw [Nat.mul_comm z, Nat.mul_assoc]
  omega

/-- Each Seymour vertex with nonzero outdegree has a distinct partner. -/
theorem partner (hr : IsOriented r) (x : V) (hx : 0 < (firstNeighbors r x).card)
    (hs : (firstNeighbors r x).card ≤ (secondNeighbors r x).card) :
    ∃ y, y ≠ x ∧ (firstNeighbors r x).card * (firstNeighbors r y).card ≤
      (secondNeighbors r x).card * (secondNeighbors r y).card := by
  classical
  let O := firstNeighbors r x
  let S := secondNeighbors r x
  let k := Fintype.card V + 1
  let m := k * O.card
  let M := k * S.card + 1
  have hm : m ≤ M := (Nat.mul_le_mul_left k hs).trans (Nat.le_succ _)
  let w : V → ℕ := fun u => if u ∈ S then m else M
  have hlo (u : V) : m ≤ w u := by dsimp [w]; split <;> omega
  have hup (u : V) : w u ≤ M := by dsimp [w]; split <;> omega
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨y,_,hy⟩ := exact_weighted hr w ⟨x,(Nat.mul_pos hk hx).trans_le (hlo x)⟩
  have hne : y ≠ x := by
    rintro rfl
    have h₁ : ∑ u ∈ O, w u = O.card * M := by
      apply sum_const_nat
      intro u hu
      exact ite_eq_right (fun h => (mem_secondNeighbors.mp h).2.1 (mem_firstNeighbors.mp hu))
    have h₂ : ∑ u ∈ S, w u = S.card * m := sum_const_nat fun _ hu => ite_eq_left hu
    change (∑ u ∈ O, w u) ≤ ∑ u ∈ S, w u at hy
    rw [h₁,h₂] at hy
    unfold M m at hy
    have he : O.card * (k*S.card) = S.card * (k*O.card) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
    rw [Nat.mul_add,Nat.mul_one,he] at hy
    change 0 < O.card at hx
    omega
  refine ⟨y,hne,round_down (Nat.lt_succ_of_le (card_le_univ _)) ?_⟩
  have l := sum_le_sum (s := firstNeighbors r y) (fun u _ => hlo u)
  have u := sum_le_sum (s := secondNeighbors r y) (fun u _ => hup u)
  simp only [sum_const,smul_eq_mul] at l u
  exact l.trans (hy.trans u)

theorem two_step_product [Nonempty V] (hr : IsOriented r)
    (ho : ∀ x, 0 < (firstNeighbors r x).card) :
    ∃ x y, y ≠ x ∧ (firstNeighbors r x).card ≤ (secondNeighbors r x).card ∧
      (firstNeighbors r x).card * (firstNeighbors r y).card ≤
      (secondNeighbors r x).card * (secondNeighbors r y).card := by
  obtain ⟨x,hx⟩ := exists_goodVertex r hr
  obtain ⟨y,hy,h⟩ := partner hr x (ho x) hx
  exact ⟨x,y,hy,hx,h⟩

end
end Triangle
