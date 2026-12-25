module
public import Range.Passive
@[expose] public section
noncomputable section
namespace SignRange
open Finset
variable {k h : ℕ}

theorem makes_prod {J R : Type*} [CommRing R] {P : R → Prop}
    (s : Finset J) (u : J → R) (h : ∀ i ∈ s, P (u i)) : Makes P #s (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Makes.empty P
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi,mul_comm]
    exact (ih (fun j hj => h j (mem_insert_of_mem hj))).mul (Makes.one (h i (mem_insert_self ..)))

theorem signed_set {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    (x : J → R) (s : Finset J) :
    signedSum x univ (fun i => decide (i ∉ s)) = (∑ i, x i)-2*(∑ i ∈ s, x i) := by
  have he (i : J) : (sign (decide (i ∉ s)):R)*x i=x i - 2*(if i∈s then x i else 0) := by
    by_cases hi : i ∈ s <;> simp [sign,hi]; ring
  simp only [signedSum,he,sum_sub_distrib,← mul_sum,← sum_filter]
  simp

variable [NeZero h]
def path (k h : ℕ) [NeZero h] (L j : ℕ) : Space k h :=
  total k h - 2*(prev (row k h) j + if j=L then 0 else row k h j)

theorem path_col {L j : ℕ} (hl : L≤h) (hj : j≤L) (f : Fin k → Bool) :
    Column (path k h L j + signedSum (active k h) univ f) := by
  have e : ∃ s : Finset (Fin h), (∑ i ∈ s, passive k h i) =
      prev (row k h) j + if j=L then 0 else row k h j := by
    by_cases h0 : j=0
    · subst j
      by_cases hL : 0=L
      · exact ⟨∅,by simp [prev,hL]⟩
      · exact ⟨{index h 0},by simp [prev,row,hL]⟩
    rw [prev,ite_eq_right h0]
    by_cases hL : j=L
    · exact ⟨{index h (j-1)},by simp [hL,row]⟩
    have hn : index h (j-1) ≠ index h j := by
      intro e
      have := congrArg Fin.val e
      rw [index_eq _ (by omega),index_eq _ (by omega)] at this
      omega
    exact ⟨{index h (j-1),index h j},by simp [hn,hL,row]⟩
  obtain ⟨s,he⟩ := e
  have hc := col f (fun i => decide (i ∉ s))
  rw [signed_set,he] at hc
  exact hc

theorem erase_split (L j : ℕ) (hj : j≤L) {R : Type*} [CommMonoid R] (p : ℕ → R) :
    ∏ i ∈ (range (L+1)).erase j, p i =
      (∏ i ∈ range j, p i)*(∏ i ∈ range (L-j), p (L-i)) := by
  let u := (range (L-j)).image (fun i => L-i)
  have h1 : (range (L+1)).erase j = range j ∪ u := by
    ext a
    simp only [mem_erase,mem_range,mem_union,u,mem_image]
    constructor
    · intro ha
      by_cases he : a<j
      · exact Or.inl he
      · exact Or.inr ⟨L-a,by omega,by omega⟩
    · rintro (ha|⟨b,hb,rfl⟩) <;> omega
  have hd : Disjoint (range j) u := by
    rw [disjoint_left]
    intro i hi hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    simp only [mem_range] at hi hb
    omega
  rw [h1,prod_union hd,prod_image]
  intro a ha b hb eq
  simp only [mem_coe,mem_range] at ha hb
  dsimp at eq
  omega

theorem cofactor (k h L j : ℕ) [NeZero h] (hl : L≤h) (hj : j≤L) :
    mark k h * total k h ^ (h-L) * (∏ i ∈ (range (L+1)).erase j, path k h L i) =
      (both (2*j) (2*(L-j)) fac h:Space k h)*volume (Idx k h) := by
  rw [← path_top k h L j hl hj,chain_prod (row k h) _ (fun _ => nil _),
    chain_prod (fun i => row k h (L-1-i)) _ (fun _ => nil _),erase_split _ _ hj,mul_assoc (mark _ _ * _)]
  congr 1
  congr 1
  · apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [path,link,ite_eq_right (by omega : i≠L)]
  · apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [path,link,prev,prev,ite_eq_right (by omega : L-i≠0),
      show L-i-1=L-1-i by omega,add_comm (row k h (L-1-i))]
    by_cases e : i=0
    · simp [e]
    · rw [ite_eq_right (by omega : L-i≠L),ite_eq_right e]
      rw [show L-1-(i-1)=L-i by omega]

end SignRange
