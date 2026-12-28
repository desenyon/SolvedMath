module
public import CommonLists

@[expose] public section
namespace Independent
variable {ι α β : Type} [Fintype ι] [Fintype α] [LinearOrder β]

abbrev Slots (ι α : Type) := ι → α → ℕ
abbrev Queries (ι α : Type) := ι × α × α

def batch (M : ι → Matroid α) (s : Slots ι α) (j : Queries ι α) : Prop :=
  let (i,x,y) := j
  (M i).Indep ({z | s i z = s i x ∧ z ≠ x} ∪ {y})

def partitioned (M : ι → Matroid α) (d : ι → ℕ) (s : Slots ι α) : Prop :=
  ∀ i, (∀ x, s i x < d i + 1) ∧ (∀ j, (M i).Indep (s i ⁻¹' {j}))

def lists (L : α → Finset β) (M : ι → Matroid α) (g : α → β) : Prop :=
  (∀ x, g x ∈ L x) ∧ (∀ b i, (M i).Indep (g ⁻¹' {b}))

theorem protocol (d : ι → ℕ) (L : α → Finset β)
    (h : ∀ x, 1 + ∑ i, d i ≤ (L x).card) :
    let n := Fintype.card α
    let D := ∑ i, d i
    let T := n * (D * (2 * (n * (D+1)) + 1))
    Fintype.card (Fin T × Queries ι α) = T * (Fintype.card ι * (n * n)) ∧
    ∃ (step : Slots ι α → (Queries ι α → Prop) → Slots ι α) (read : Slots ι α → α → β),
      ∀ M s, partitioned M d s →
        lists L M (read ((fun p => step p (batch M p))^[T] s)) := by
  classical
  dsimp only
  constructor
  · simp [Queries,Fintype.card_prod]
  obtain ⟨l,out,⟨r,hr⟩,works⟩ := Paint.common d L
    (fun x => by have := h x; omega)
  refine ⟨fun p a => r p (fun i x y => a (i,x,y)),out,?_⟩
  intro M s hs
  have he (p : Slots ι α) :
      (fun i x y => batch M p (i,x,y)) = Paint.Answers M p := by
    funext i x y
    have eq : {z | p i z = p i x ∧ z ≠ x} ∪ {y} = Paint.test (p i) x y := by
      ext z
      simp [Paint.test,Paint.rem]
    change (M i).Indep _ = (M i).Indep _
    rw [eq]
  simp_rw [he]
  have result := works r hr M s ⟨fun i x => Nat.le_of_lt_succ ((hs i).1 x),fun i => (hs i).2⟩
  exact ⟨result.1,fun b i => result.2 i b⟩

theorem list_coloring (d : ι → ℕ) (L : α → Finset β) (M : ι → Matroid α)
    (h : ∀ x, 1 + ∑ i, d i ≤ (L x).card)
    (single : ∀ i, ∃ p : α → Fin (d i + 1), ∀ j, (M i).Indep (p ⁻¹' {j})) :
    ∃ g : α → β, (∀ x, g x ∈ L x) ∧ (∀ b i, (M i).Indep (g ⁻¹' {b})) := by
  choose p hp using single
  obtain ⟨_,step,read,ok⟩ := protocol d L h
  have v : partitioned M d (fun i x => (p i x).val) := by
    intro i
    refine ⟨fun x => (p i x).isLt,?_⟩
    intro j
    by_cases lt : j < d i + 1
    · apply (hp i ⟨j,lt⟩).subset
      exact fun _ hx => Fin.ext hx
    have empty : (fun x => (p i x).val) ⁻¹' {j} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact lt ((show (p i x).val = j from hx) ▸ (p i x).isLt)
    rw [empty]
    exact (M i).empty_indep
  exact ⟨_,ok M _ v⟩

theorem resolution [Nonempty ι] (d : ι → ℕ) (L : α → Finset β) (M : ι → Matroid α)
    (K : ℕ) (upper : ∀ i, d i + 1 ≤ K)
    (h : ∀ x, 1 + ∑ i, d i ≤ (L x).card)
    (single : ∀ i, ∃ p : α → Fin (d i + 1), ∀ j, (M i).Indep (p ⁻¹' {j})) :
    (1 + ∑ i, d i ≤ Fintype.card ι * K) ∧
    ∃ g : α → β, (∀ x, g x ∈ L x) ∧ (∀ b i, (M i).Indep (g ⁻¹' {b})) := by
  refine ⟨?_,list_coloring d L M h single⟩
  have ar : (∑ i, (d i + 1)) ≤ ∑ _i : ι, K :=
    Finset.sum_le_sum (fun i _ => upper i)
  simp [Finset.sum_add_distrib] at ar
  have ne : 0 < Fintype.card ι := Fintype.card_pos
  omega

end Independent
