import Ten

/-! Label small pieces by removing sinks, leaving a possible directed square. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Tenth
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem sink3 (k : Packed r) (S : Finset V) (n : S.card = 3) :
    ∃ c ∈ S, ∀ v ∈ S, ¬r c v := by
  classical
  have ne : S ≠ univ := by
    intro h
    rw [h,card_univ] at n
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have := k.ten
    omega
  obtain ⟨c,hc,b⟩ := k.proper (card_pos.mp (by omega : 0 < S.card)) ne
    (w := fun _ => 1) (fun _ _ => Int.zero_lt_one)
  refine ⟨c,hc,?_⟩
  simp only [coeff,mark,mul_one,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_ite_eq,hc,ite_true,← sum_filter,sum_const,nsmul_eq_mul,mul_one,n] at b
  intro v xv cv
  have m : 0 < (S.filter (r c)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨xv,cv⟩⟩
  change 3*((S.filter (r c)).card : ℤ) + 1 - ↑(3:ℕ) ≤ 0 at b
  omega

theorem sort2 (k : Packed r) (S : Finset V) (n : S.card = 2) :
    ∃ a b, S = {a,b} ∧ ¬r b a := by
  obtain ⟨a,b,_,h⟩ := card_eq_two.mp n
  by_cases e : r b a
  · exact ⟨b,a,h.trans (pair_comm a b),k.oriented.asymmetric e⟩
  exact ⟨a,b,h,e⟩

theorem sort3 (k : Packed r) (S : Finset V) (n : S.card = 3) :
    ∃ a b c, S = {a,b,c} ∧ ¬r b a ∧ ¬r c a ∧ ¬r c b := by
  obtain ⟨c,hc,e⟩ := sink3 k S n
  obtain ⟨a,b,h,ba⟩ := sort2 k (S.erase c) (by rw [card_erase_of_mem hc,n])
  have m : S = {a,b,c} := by
    conv => lhs; rw [← insert_erase hc,h]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  exact ⟨a,b,c,m,ba,e a (by simp [m]),e b (by simp [m])⟩

theorem first2 (k : Packed r) (S : Finset V) (lo : 2 ≤ S.card) (hi : S.card ≤ 3) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬r b a ∧
    ∀ c ∈ S, c ≠ a → c ≠ b → ¬r c a ∧ ¬r c b := by
  rcases (show S.card = 2 ∨ S.card = 3 by omega) with h|h
  · obtain ⟨a,b,m,ba⟩ := sort2 k S h
    have ne : a ≠ b := by intro he; simp [m,he] at h
    refine ⟨a,b,by simp [m],by simp [m],ne,ba,?_⟩
    intro c hc ca cb
    simp [m,ca,cb] at hc
  obtain ⟨a,b,c,m,ba,ca,cb⟩ := sort3 k S h
  have ne : a ≠ b := by
    intro he
    rw [m,he,insert_idem] at h
    have : ({b,c} : Finset V).card ≤ 2 := card_le_two
    omega
  refine ⟨a,b,by simp [m],by simp [m],ne,ba,?_⟩
  intro x hx xa xb
  simp [m,xa,xb] at hx
  exact hx.symm ▸ And.intro ca cb

theorem sort4 (k : Packed r) (S : Finset V) (n : S.card = 4) :
    ∃ a b c d, S = {a,b,c,d} ∧ ¬r b a ∧ ¬r c a ∧ ¬r c b ∧ ¬r d b ∧ ¬r d c ∧
      (r d a → r a b ∧ r b c ∧ r c d) := by
  by_cases sink : ∃ d ∈ S, ∀ v ∈ S, ¬r d v
  · obtain ⟨d,hd,e⟩ := sink
    obtain ⟨a,b,c,h,ba,ca,cb⟩ := sort3 k (S.erase d) (by rw [card_erase_of_mem hd,n])
    have m : S = {a,b,c,d} := by
      conv => lhs; rw [← insert_erase hd,h]
      ext x
      simp only [mem_insert,mem_singleton]
      tauto
    exact ⟨a,b,c,d,m,ba,ca,cb,e b (by simp [m]),e c (by simp [m]),
      fun da => (e a (by simp [m]) da).elim⟩
  push Not at sink
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,ab⟩ := sink a ha
  obtain ⟨c,hc,bc⟩ := sink b hb
  obtain ⟨d,hd,cd⟩ := sink c hc
  have ad : a ≠ d := fun h => k.free ⟨a,b,c,ab,bc,h.symm ▸ cd⟩
  have sub : ({a,b,c,d} : Finset V) ⊆ S := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have sz : ({a,b,c,d} : Finset V).card = 4 := by
    simp [different k.oriented ab,apart k.oriented ab bc,ad,different k.oriented bc,
      apart k.oriented bc cd,different k.oriented cd]
  exact ⟨a,b,c,d,(eq_of_subset_of_card_le sub (by omega)).symm,k.oriented.asymmetric ab,
    fun ca => k.free ⟨a,b,c,ab,bc,ca⟩,k.oriented.asymmetric bc,
    fun db => k.free ⟨b,c,d,bc,cd,db⟩,k.oriented.asymmetric cd,fun _ => ⟨ab,bc,cd⟩⟩

end
end Triangle.Strict.Tenth
