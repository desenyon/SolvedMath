module
public import Range.Chain
public import Range.Columns
@[expose] public section
noncomputable section
namespace BinaryRange
open Finset
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

theorem vanish {J : Type*} {s : Finset J} {x : J → R} (hx : ∀ i, x i*x i=0)
    {i : J} (hi : i ∈ s) : (∏ j ∈ s, x j) * x i = 0 := by
  classical
  rw [← prod_erase_mul _ _ hi,mul_assoc,hx,mul_zero]

def sign (b : Bool) : ℤ := if b then 1 else 0
def signedSum {J : Type*} (x : J → R) (s : Finset J) (f : J → Bool) :=
  ∑ i ∈ s, (sign (f i):R)*x i

theorem fill (y : J → R) (hy : ∀ i, y i*y i=0) (s : Finset J) (n : ℕ)
    (hn : #s+n=Fintype.card J) :
    (∏ i ∈ s, y i)*(∑ i, y i)^n=(fac n:R)*(∏ i, y i) := by
  induction n generalizing s with
  | zero =>
    have e : s=univ := eq_univ_of_card s (by omega)
    simp [e,fac]
  | succ n ih =>
    have he : #(sᶜ : Finset J)=n+1 := by rw [card_compl]; omega
    rw [pow_succ',← mul_assoc,mul_sum,sum_mul,← sum_add_sum_compl s]
    rw [sum_eq_zero (s:=s) (by
      intro i hi
      rw [vanish hy hi,zero_mul]),zero_add]
    calc
      _ = ∑ _ ∈ sᶜ, (fac n:R)*(∏ i, y i) := by
        refine sum_congr rfl ?_
        intro i hi
        have h := mem_compl.mp hi
        rw [mul_comm _ (y i),← prod_insert h,ih _ (by rw [card_insert_of_notMem h];omega)]
      _ = _ := by
        rw [sum_const,he,nsmul_eq_mul,fac_step (n+1) (by omega)]
        push_cast
        simp [mul_assoc]

abbrev Idx (k h : ℕ) := Fin k ⊕ Fin h
abbrev Space (k h : ℕ) := Box (Idx k h)
variable {k h : ℕ}
def active (k h : ℕ) (i : Fin k) : Space k h := var (.inl i)
def passive (k h : ℕ) (i : Fin h) : Space k h := var (.inr i)
def total (k h : ℕ) : Space k h := ∑ j, passive k h j
def mark (k h : ℕ) : Space k h := ∏ i, active k h i

theorem volume_sum (k h : ℕ) :
    volume (Idx k h) = mark k h * ∏ j, passive k h j := by
  rw [volume,Fintype.prod_sum_type]
  rfl

theorem col (f : Fin k → Bool) (g : Fin h → Bool) :
    Column (signedSum (passive k h) univ g + signedSum (active k h) univ f) := by
  refine ⟨Sum.elim (fun i => sign (f i)) (fun i => sign (g i)),?_,?_⟩
  · rintro (i|i) <;> simp [sign]
  · rw [Fintype.sum_sum_type,add_comm]
    rfl

variable [NeZero h]
def index (h : ℕ) [NeZero h] (i : ℕ) := Fin.ofNat h i
def row (k h : ℕ) [NeZero h] (i : ℕ) := passive k h (index h i)
theorem index_eq (i : ℕ) (hi : i<h) : (index h i).val=i := Nat.mod_eq_of_lt hi

theorem path_top (k h L j : ℕ) [NeZero h] (hl : L≤h) (hj : j≤L) :
    mark k h * total k h ^ (h-L) * chain (row k h) (total k h) (2*j) *
      chain (fun i => row k h (L-1-i)) (total k h) (2*(L-j)) =
      (both (2*j) (2*(L-j)) fac h:Space k h)*volume (Idx k h) := by
  have e := eval_both (row k h) (fun i => row k h (L-1-i)) (total k h)
    (volume (Idx k h)) (mark k h) j (L-j) h (by omega)
  rw [Nat.add_sub_of_le hj] at e
  apply e
  intro s hs t ht
  let f := index h
  let g := fun i => index h (L-1-i)
  have hf (i) (hi : i∈s) : (f i).val=i :=
    index_eq i (by have := mem_range.mp (hs hi); omega)
  have hg (i) (hi : i∈t) : (g i).val=L-1-i :=
    index_eq _ (by have := mem_range.mp (ht hi); omega)
  have h1 : Set.InjOn f s := by
    intro i hi u hu eq
    rw [← hf i hi,← hf u hu,eq]
  have h2 : Set.InjOn g t := by
    intro i hi u hu eq
    have e1 := mem_range.mp (ht hi)
    have e2 := mem_range.mp (ht hu)
    have e3 := congrArg Fin.val eq
    rw [hg i hi,hg u hu] at e3
    omega
  have dis : Disjoint (s.image f) (t.image g) := by
    rw [disjoint_left]
    intro r hr hr'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨u,hu,eq⟩ := mem_image.mp hr'
    have e1 := mem_range.mp (hs hi)
    have e2 := mem_range.mp (ht hu)
    have e3 := congrArg Fin.val eq
    rw [hg u hu,hf i hi] at e3
    omega
  have h3 := fill (passive k h) (fun i => nil _) (s.image f ∪ t.image g) (h- #s- #t)
    (by
      rw [card_union_of_disjoint dis,card_image_of_injOn h1,card_image_of_injOn h2,Fintype.card_fin]
      have h4 := (card_le_card hs).trans (card_range _).le
      have h5 := (card_le_card ht).trans (card_range _).le
      omega)
  rw [prod_union dis,prod_image h1,prod_image h2] at h3
  rw [volume_sum,mul_left_comm (fac _ : Space k h),← h3]
  unfold total row f g
  ring

end BinaryRange
