module
public import N.Slots

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {α : Type} [Finite α] {M N : Matroid α} {S T : Set α} {k : ℕ}

def Paving (M : Matroid α) :=
  ∀ I ⊆ M.E, I.ncard < M.eRank.toNat → M.Indep I

theorem synchronize (hk : 0 < k)
    (a : ∀ I ⊆ S, k * I.ncard < max S.ncard T.ncard → M.Indep I)
    (b : ∀ I ⊆ T, k * I.ncard < max S.ncard T.ncard → N.Indep I)
    {x y : α → Fin k} (h : Proper M S x) (j : Proper N T y) :
    ∃ c : α → Fin k, Proper M S c ∧ Proper N T c := by
  let n := max S.ncard T.ncard
  have l : ∃ r, 0 < r ∧ n ≤ k*r := by
    exact ⟨n+1,Nat.succ_pos _,le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ hk)⟩
  let r := Nat.find l
  have hr : 0 < r := (Nat.find_spec l).1
  have z : n ≤ k*r := (Nat.find_spec l).2
  have minimal (d : ℕ) (p : 0 < d) (q : d < r) : k*d < n := by
    by_contra! e
    exact q.not_ge (Nat.find_min' l ⟨p,e⟩)
  have s : Small M r S := by
    intro I sub q
    by_cases p : 0 < I.ncard
    · exact a I sub (minimal _ p q)
    rw [(ncard_eq_zero).mp (Nat.eq_zero_of_not_pos p)]
    exact M.empty_indep
  have t : Small N r T := by
    intro I sub q
    by_cases p : 0 < I.ncard
    · exact b I sub (minimal _ p q)
    rw [(ncard_eq_zero).mp (Nat.eq_zero_of_not_pos p)]
    exact N.empty_indep
  obtain ⟨f,i,e⟩ := assign hk hr ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)
    (S := S) (T := T)
  obtain ⟨U,u,v⟩ := common (compatible i hr s h) (compatible e hr t j)
  choose c hc using fun w => u.1.cover (f w)
  exact ⟨c,read_back i s u hc,read_back e t v hc⟩

theorem bound {x : α → Fin k} (h : Proper M S x) :
    S.ncard ≤ k*M.eRank.toNat := by
  apply limit x h
  intro I _ m
  obtain ⟨B,b,u⟩ := m.exists_isBase_superset
  rw [← b.encard_eq_eRank,← ncard_def]
  exact ncard_le_ncard u

theorem pair (hk : 0 < k) (p : Paving M) (q : Paving N)
    {x y : α → Fin k} (h : Proper M M.E x) (g : Proper N M.E y) (e : M.E = N.E) :
    ∃ c : α → Fin k, Proper M M.E c ∧ Proper N M.E c := by
  apply synchronize hk _ _ h g
  · intro I i l
    rw [max_self] at l
    exact p I i (Nat.lt_of_mul_lt_mul_left (l.trans_le (bound h)))
  intro I i l
  rw [max_self] at l
  exact q I (i.trans e.subset) (Nat.lt_of_mul_lt_mul_left (l.trans_le (bound g)))

theorem coherent (hk : 0 < k) (p : Paving M) (s : S ⊆ M.E) (t : T ⊆ M.E)
    {x y : α → Fin k} (h : Proper M S x) (g : Proper M T y) :
    ∃ c : α → Fin k, Proper M S c ∧ Proper M T c := by
  have b := max_le (bound h) (bound g)
  exact synchronize hk
    (fun I i l => p I (i.trans s) (Nat.lt_of_mul_lt_mul_left (l.trans_le b)))
    (fun I i l => p I (i.trans t) (Nat.lt_of_mul_lt_mul_left (l.trans_le b))) h g
