module
public import Range.Selector
public import Range.Bounds
@[expose] public section
noncomputable section
namespace BinaryRange
open Finset

theorem lin_prod {R : Type*} [CommRing R] (B : R) (u w : ℕ → R) (s : Finset ℕ)
    (h : ∀ i j, B*w i*w j=0) :
    B*(∏ i ∈ s, (u i+w i)) = B*(∏ i ∈ s, u i)+
      ∑ i ∈ s, B*w i*(∏ j ∈ s.erase i, u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh : B*w i*(∏ j ∈ s, (u j+w j))=B*w i*(∏ j ∈ s, u j) := by
      have e : ∀ t : Finset ℕ, B*w i*(∏ j ∈ t, (u j+w j))=B*w i*(∏ j ∈ t, u j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj h1 =>
          rw [prod_insert hj,prod_insert hj,← mul_assoc,mul_add,h,add_zero,
            mul_right_comm _ (u j),h1]
          ring
      exact e s
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi,add_mul,mul_add,
      ← mul_assoc B (w i),hh,mul_left_comm B (u i),ih]
    have e : (∑ t ∈ s, B*w t*(∏ j ∈ (insert i s).erase t, u j)) =
        u i*(∑ t ∈ s, B*w t*(∏ j ∈ s.erase t, u j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have ht' : t ≠ i := by rintro rfl; contradiction
      rw [erase_insert_of_ne ht'.symm,prod_insert (show i ∉ s.erase t from fun h => hi (mem_of_mem_erase h))]
      ring
    rw [e]
    ring

variable {R J : Type*} [CommRing R] [Fintype J]

theorem bits {x : J → R} {w : R} (hw : Subsum x univ w) :
    ∃ g, w=signedSum x univ g := by
  classical
  obtain ⟨s,_,rfl⟩ := hw
  refine ⟨fun i => decide (i∈s),?_⟩
  have e (i : J) : (sign (decide (i ∈ s)):R)*x i = if i∈s then x i else 0 := by
    by_cases h : i∈s <;> simp [sign,h]
  simp only [signedSum,e,← sum_filter]
  simp

theorem overflow {y : J → R} (hy : ∀ i, y i*y i=0)
    (s : Finset ℕ) (u : ℕ → R) (hu : ∀ i ∈ s, ∃ g, u i=signedSum y univ g)
    (t : Finset J) (ht : Fintype.card J < #s+#t) :
    (∏ j ∈ t,y j)*(∏ i ∈ s,u i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have := card_le_univ t
    simp at ht
    omega
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := hu i (mem_insert_self ..)
    rw [card_insert_of_notMem hi] at ht
    rw [prod_insert hi,hg,signedSum,sum_mul,mul_sum]
    apply sum_eq_zero
    intro j _
    rw [mul_assoc _ (y j),mul_left_comm,← mul_assoc _ (y j)]
    by_cases hj : j ∈ t
    · rw [vanish hy hj,zero_mul,mul_zero]
    · rw [mul_comm _ (y j),← prod_insert hj,
        ih (fun i h => hu i (mem_insert_of_mem h)) _ (by rw [card_insert_of_notMem hj];omega),mul_zero]

variable {k h : ℕ}

theorem small (k : ℕ) (hk : 0<k) (d : ℤ) (hd : 0≤d) (hb : d≤2^(k-1)) :
    Realized (Fin k) d := by
  obtain ⟨B,hB,_,g⟩ := selector (x:=@var (Fin k)) nil univ
    (by rw [← card_pos,card_univ,Fintype.card_fin]; exact hk)
  rw [card_univ,Fintype.card_fin] at hB g
  obtain ⟨v,hv,he⟩ := g d hd hb
  have hc (a : Box (Fin k)) (ha : Subsum var univ a) : Column a := by
    obtain ⟨f,hf⟩ := bits ha
    exact ⟨fun i => sign (f i),fun i => by simp [sign],hf⟩
  obtain ⟨p,hp,e⟩ := finish ((hB.weaken hc).mul (Makes.one (hc v hv))) (by simp;omega)
  have : p=d := volume_inj (e.symm.trans he)
  exact this ▸ hp

variable [NeZero h]
theorem output (hk : 0<k) (d : ℕ → ℤ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 2^(k-1)) :
    Realized (Fin (k+h)) (∑ j ∈ range (h+1),d j*E h j) := by
  obtain ⟨B,hB,_,g⟩ := selector (x:=active k h) (fun _ => nil _) univ
    (by rw [← card_pos,card_univ,Fintype.card_fin]; exact hk)
  rw [card_univ,Fintype.card_fin] at hB g
  choose w hw he using fun j => g (d j) (hd j).1 (hd j).2
  let u := path k h h
  let s := range (h+1)
  have hu (i) (hi : i∈s) : ∃ g, u i=signedSum (passive k h) univ g :=
    path_bits le_rfl (Nat.le_of_lt_succ (mem_range.mp hi))
  have hz : ∏ i ∈ s,u i=0 := by
    simpa using overflow (y:=passive k h) (fun _ => nil _) s u hu ∅ (by simp [s])
  have hc (a : Space k h) (ha : Subsum (active k h) univ a) : Column a := by
    obtain ⟨f,rfl⟩ := bits ha
    simpa [signedSum,sign] using col f (fun _ : Fin h => false)
  have hm := makes_prod (P:=Column) s (fun i => u i+w i) (by
    intro i hi
    obtain ⟨f,hf⟩ := bits (hw i)
    obtain ⟨g,hg⟩ := hu i hi
    rw [hf,hg]; exact col f g)
  obtain ⟨p,hp,hp'⟩ := finish ((hB.weaken hc).mul hm)
    (by simp [s,Idx];omega)
  have hh (i j) : B*w i*w j=0 := by
    rw [he,mul_assoc,annihilate (x:=active k h) (fun _ => nil _) (hw j),mul_zero]
  rw [lin_prod B u w s hh,hz,mul_zero,zero_add] at hp'
  have hpval : p=∑ j ∈ range (h+1),d j*E h j := by
    apply volume_inj (I:=Idx k h)
    rw [← hp',Int.cast_sum,sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    have ht := cofactor k h h j le_rfl (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [Nat.sub_self,pow_zero,mul_one] at ht
    rw [he,Int.cast_mul,mul_assoc,mul_assoc]
    exact congrArg (fun a => (d j:Space k h)*a) ht
  rw [← hpval]
  exact transport finSumFinEquiv hp

end BinaryRange
