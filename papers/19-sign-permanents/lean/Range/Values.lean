module
public import Range.Output
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace SignRange
open Finset

def values (n : ℕ) : Finset ℤ :=
  univ.image fun f : Fin n → Fin n → Bool =>
    (Matrix.of fun i j => sign (f i j)).permanent

theorem values_iff {n : ℕ} {p : ℤ} : p ∈ values n ↔ Realized (Fin n) p := by
  rw [values,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact ⟨_,fun i j => by simp [Matrix.of_apply,sign],rfl⟩
  · rintro ⟨A,hA,rfl⟩
    let f := fun i j => decide (A i j=1)
    refine ⟨f,mem_univ _,?_⟩
    congr 1
    ext i j
    rcases hA i j with e|e <;> simp [sign,e,f]

theorem upper (n : ℕ) : #(values n) ≤ 2*n.factorial+1 := by
  have h : values n ⊆ Icc (-(n.factorial:ℤ)) (n.factorial:ℤ) := by
    intro p hp
    obtain ⟨A,hA,rfl⟩ := values_iff.mp hp
    rw [mem_Icc,← abs_le,Matrix.permanent]
    apply (abs_sum_le_sum_abs _ _).trans
    have ha (i j : Fin n) : |A i j|=1 := by rcases hA i j with e|e <;> simp [e]
    simp [abs_prod,ha,Fintype.card_perm]
  apply (card_le_card h).trans
  rw [Int.card_Icc]
  omega

variable {k h L d : ℕ}

theorem realize [NeZero h] {u : Space k h}
    (hu : Makes (Allowed (active k h) univ (total k h)) (d+(h-L)) u)
    (hk : k=d+1) (hl : L≤h) (f : ℕ → Fin k → Bool) :
    ∃ p ∈ values (k+h), u*table k h L f = (p:Space k h)*volume (Idx k h) := by
  have ht : Makes Column #(range (L+1)) (table k h L f) := makes_prod _ _
    fun j hj => path_col hl (Nat.lt_succ_iff.mp (mem_range.mp hj)) (f j)
  have hc : Fintype.card (Idx k h) = k+h := by simp [Idx]
  obtain ⟨p,hp,he⟩ := finish ((hu.weaken allow_col).mul ht) (by rw [card_range,hc]; omega)
  exact ⟨p,values_iff.mpr (transport (Fintype.equivFinOfCardEq hc) hp),he⟩

theorem response [NeZero h] (hk : k=d+1) (hd : 0<d) (hl : L≤h)
    (hs : (∑ i : Fin k, 2^i.val)*2^d≤h-L) :
    ∃ T : Space k h, ∀ f : ℕ → Fin k → Bool, ∃ p ∈ values (k+h), ∃ q ∈ values (k+h),
      ((p-q-score h L f*factor d:ℤ):Space k h)*volume (Idx k h)=T := by
  obtain ⟨a,b,ha,hb,he⟩ := create (x:=active k h) (fun _ => nil _)
    ((Fintype.card_fin k).trans hk) hd (total k h) _ hs
  simp only [Int.natCast_pow] at he
  refine ⟨(a-b)*(∏ i ∈ range (L+1),path k h L i),?_⟩
  intro f
  obtain ⟨p,hp,ep⟩ := realize ha hk hl f
  obtain ⟨q,hq,eq⟩ := realize hb hk hl f
  refine ⟨p,hp,q,hq,?_⟩
  have e := output hl he f
  rw [sub_mul a,ep,eq] at e
  rw [Int.cast_sub,Int.cast_sub,sub_mul,sub_mul,e,add_sub_cancel_right]

end SignRange
