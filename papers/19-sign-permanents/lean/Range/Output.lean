module
public import Range.Path
@[expose] public section
noncomputable section
namespace SignRange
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

variable {k h : ℕ}
def bin (f : Fin k → Bool) := ∑ i, sign (f i)*2^i.val
def entry (L h j : ℕ) := both (2*j) (2*(L-j)) fac h
def score (h L : ℕ) (f : ℕ → Fin k → Bool) : ℤ := ∑ j ∈ range (L+1), bin (f j)*entry L h j

theorem act {B : Space k h} {c : ℤ} {n : ℕ}
    (hb : ∀ i, B*active k h i = ((2^i.val*c:ℤ):Space k h)*mark k h*total k h^n)
    (f : Fin k → Bool) :
    B*signedSum (active k h) univ f = ((bin f*c:ℤ):Space k h)*mark k h*total k h^n := by
  rw [signedSum,bin,mul_sum,sum_mul,Int.cast_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,hb]
  push_cast
  ring

variable [NeZero h]
def table (k h : ℕ) [NeZero h] (L : ℕ) (f : ℕ → Fin k → Bool) : Space k h :=
  ∏ j ∈ range (L+1), (path k h L j+signedSum (active k h) univ (f j))

theorem output {L : ℕ} (hl : L≤h) {B : Space k h} {c : ℤ}
    (hb : ∀ i, B*active k h i = ((2^i.val*c:ℤ):Space k h)*mark k h*total k h^(h-L))
    (f : ℕ → Fin k → Bool) :
    B*table k h L f = B*(∏ i ∈ range (L+1),path k h L i)+
      ((score h L f*c:ℤ):Space k h)*volume (Idx k h) := by
  have e (i j : ℕ) : B*signedSum (active k h) univ (f i)*signedSum (active k h) univ (f j)=0 := by
    rw [act hb,mul_right_comm _ (total k h^(h-L)),mul_assoc _ (mark k h)]
    have he : mark k h*signedSum (active k h) univ (f j)=0 := by
      have ht := allow_absorb (x:=active k h) (fun _ => nil _) univ 0 _
        (show Allowed (active k h) univ 0 (signedSum (active k h) univ (f j)) from
          ⟨f j,by simp⟩)
      simpa [mark] using ht
    rw [he,mul_zero,zero_mul]
  rw [table,lin_prod B (path k h L) (fun j => signedSum (active k h) univ (f j)) _ e,
    score,sum_mul,Int.cast_sum,sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ht := mem_range.mp hj
  rw [act hb,entry]
  calc
    _ = ((bin (f j)*c:ℤ):Space k h)*(mark k h * total k h^(h-L) *
        (∏ i ∈ (range (L+1)).erase j, path k h L i)) := by ring
    _ = _ := by rw [cofactor k h L j hl (by omega)]; push_cast; ring

end SignRange
