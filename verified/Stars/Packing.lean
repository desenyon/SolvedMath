import Stars.Loss
import Stars.Reduction

/-! Recognize a K₃,₃ component by its two open neighborhoods. -/
noncomputable section
namespace Stars
open Finset
variable {V : Type} [DecidableEq V]

def cell (N : V → Finset V) (A B : Finset V) : Prop :=
  A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧ (∀ i ∈ A, N i = B) ∧ (∀ i ∈ B, N i = A)
def covered (N : V → Finset V) (i : V) : Prop :=
  ∃ A B, i ∈ A ∧ cell N A B

def near (L : V → Finset V) (S : Finset V) :=
  S.biUnion (fun i => insert i (L i))
lemma near_bound (L : V → Finset V) (S : Finset V) (n : ℕ) (cap : ∀ i, (L i).card ≤ n) :
    (near L S).card ≤ S.card * (n+1) :=
  card_biUnion_le_card_mul _ _ _ (fun i _ => (card_insert_le ..).trans (Nat.succ_le_succ (cap i)))

lemma far {L : V → Finset V} (sy : ∀ i j, i ∈ L j → j ∈ L i)
    {S : Finset V} {i : V} (h : i ∉ near L S) :
    i ∉ S ∧ ∀ j ∈ L i, j ∉ S :=
  ⟨fun k => h (mem_biUnion.mpr ⟨i,k,mem_insert_self ..⟩),fun j k l =>
    h (mem_biUnion.mpr ⟨j,l,mem_insert_of_mem (sy j i k)⟩)⟩

def shell (L : V → Finset V) (x : V) :=
  insert x ((L x).biUnion (fun y => (L y).erase x))
lemma shell_size (L : V → Finset V) (d : ∀ i, (L i).card ≤ 3)
    (sy : ∀ i j, i ∈ L j → j ∈ L i) (x : V) : (shell L x).card ≤ 7 := by
  have h := card_biUnion_le_card_mul (L x) (fun y => (L y).erase x) 2 (by
    intro y hy;rw [card_erase_of_mem (sy _ _ hy)];have := d y;omega)
  unfold shell
  refine (card_insert_le ..).trans ?_
  have := d x;omega

omit [DecidableEq V] in
lemma cell_swap {L : V → Finset V} {A B} (h : cell L A B) : cell L B A :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

variable [Fintype V]
lemma choose_packing (L : V → Finset V) (d : ∀ i, (L i).card ≤ 3)
    (sy : ∀ i j, i ∈ L j → j ∈ L i) :
    ∃ S, packing L S ∧ ∃ T : Finset V, T.card ≤ 7*S.card ∧ ∀ i, defect L i → i ∈ T := by
  classical
  let U := univ.filter (packing L)
  have start : ∅ ∈ U := mem_filter.mpr ⟨mem_univ _,by simp [packing]⟩
  obtain ⟨S,hS,top⟩ := exists_max_image U Finset.card ⟨_,start⟩
  have p := (mem_filter.mp hS).2
  refine ⟨S,p,S.biUnion (shell L),?_,?_⟩
  · rw [mul_comm]
    exact card_biUnion_le_card_mul S _ 7 (fun i _ => shell_size L d sy i)
  intro i hi
  by_contra out
  have miss (j) (hj : j ∈ S) : i ∉ shell L j := fun k => out (mem_biUnion.mpr ⟨j,hj,k⟩)
  have is : i ∉ S := fun h => miss i h (mem_insert_self ..)
  have gap (j) (hj : j ∈ S) : Disjoint (L i) (L j) := by
    rw [disjoint_left];intro t u v
    exact miss j hj (mem_insert_of_mem (mem_biUnion.mpr ⟨t,v,mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hj is |>.symm, sy _ _ u⟩⟩))
  have bigger : packing L (insert i S) := by
    constructor
    · intro j hj; rcases mem_insert.mp hj with rfl|k;exact hi;exact p.1 _ k
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hk with rfl|b
      · exact (ne rfl).elim
      · exact gap k b
      · exact (gap j a).symm
      · exact p.2 j a k b ne
  have := top _ (mem_filter.mpr ⟨mem_univ _,bigger⟩)
  rw [card_insert_of_not_mem is] at this;omega

omit [Fintype V] in
lemma recognize (L N : V → Finset V) (d : ∀ i, (L i).card ≤ 3)
    (sy : ∀ i j, i ∈ L j → j ∈ L i) (loop : ∀ i, i ∉ L i)
    (P Q : Finset V) (short : ∀ j, j ∉ P → (L j).card = 3)
    (same : ∀ j, j ∉ Q → N j = L j)
    (i : V) (hp : i ∉ near L P) (hq : i ∉ near L (near L Q))
    (nd : ¬defect L i) : covered N i := by
  have deg := short i (far sy hp).1
  have full (j) (hj : j ∈ L i) := short j ((far sy hp).2 _ hj)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L i).card by omega)
  have eq (j) (hj : j ∈ L i) : L j = L a := by
    apply eq_of_subset_of_card_le _ (by rw [full j hj,full a ha])
    intro t ht;by_contra no
    exact nd ⟨deg,full,j,hj,a,ha,t,ht,no⟩
  have back (t) (h : t ∈ L a) : L i = L t := by
    apply eq_of_subset_of_card_le _ ((d t).trans deg.ge)
    intro j hj;apply sy;rw [eq j hj];exact h
  refine ⟨L a,L i,sy _ _ ha,full a ha,deg,?_,?_,?_⟩
  · rw [disjoint_left];intro t k l
    exact loop t ((eq t l).symm ▸ k : t ∈ L t)
  · intro t ht
    rw [same t ((far sy ((far sy hq).2 a ha)).2 t ht),back t ht]
  · intro j hj
    rw [same j (far sy ((far sy hq).2 j hj)).1,eq j hj]
end Stars
