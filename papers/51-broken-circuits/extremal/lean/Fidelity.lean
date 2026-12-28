module
public import MaxGap

@[expose] public section
noncomputable section
namespace Independent
open Set
open scoped Classical

theorem maximum_gap :
    let free := fun {V : Type} (M : Matroid V) (o : V → ℕ) (B : Set V) =>
      M.IsBase B ∧ ∀ C, M.IsCircuit C → ∀ x ∈ C, (∀ y ∈ C, o x ≤ o y) → ¬(C \ {x} ⊆ B)
    let covers := fun {V : Type} (M : Matroid V) (o : V → ℕ) (k : ℕ) =>
      ∃ A : Fin k → Set V, (∀ i, free M o (A i)) ∧ ∀ x ∈ M.E, ∃ i, x ∈ A i
    let nb := fun {V : Type} (M : Matroid V) =>
      sInf {k | ∃ o : V → ℕ, InjOn o M.E ∧ covers M o k}
    let rooted := fun {V : Type} (M : Matroid V) (B : Set V) =>
      sInf {k | ∃ o : V → ℕ, InjOn o M.E ∧
        (∀ x ∈ B, ∀ y ∈ M.E \ B, o x < o y) ∧ covers M o k}
    let parts := fun {V : Type} (M : Matroid V) =>
      sInf {k : ℕ | ∃ A : Fin k → Set V,
        (∀ i, M.Indep (A i)) ∧ ∀ x ∈ M.E, ∃ i, x ∈ A i}
    let density := fun {V : Type} (M : Matroid V) =>
      sInf {k : ℕ | ∀ S ⊆ M.E, 2 ≤ (M.eRk S).toNat →
        S.ncard ≤ 1 + k*((M.eRk S).toNat - 1)}
    let simple := fun {V : Type} (M : Matroid V) =>
      ∀ x ∈ M.E, ∀ y ∈ M.E, M.Indep {x,y}
    (∀ (V : Type) [Fintype V] (M : Matroid V) (d : ℕ),
      1 ≤ d → simple M → M.eRank.toNat = d+1 →
      (∀ o : V → ℕ, InjOn o M.E → ∃ k, k+d = M.E.ncard ∧ covers M o k) ∧
      ∀ B, M.IsBase B → nb M ≤ rooted M B ∧ rooted M B + d ≤ M.E.ncard ∧
        M.E.ncard ≤ 1 + d*density M ∧ rooted M B ≤ d*density M) ∧
    (∀ (K : Type) [Field K] [Fintype K] (c t d h : ℕ) [CharP K c],
      c.Prime → Fintype.card K = (c^t)^h → d+1 ≤ c^t →
      ∃ M : Matroid (Fin d → K), M.E = univ ∧
        (∀ S, M.Indep S ↔ LinearIndepOn K (fun x => ((1:K),x)) S) ∧
        simple M ∧ M.eRank.toNat = d+1 ∧ M.E.ncard = ((c^t)^d)^h ∧
        ∀ (k : ℕ) (o : (Fin d → K) → ℕ), InjOn o M.E → covers M o k →
          ((c^t)^d)^h ≤ ((c^t)^d-1)^h + k) ∧
    (∀ c d m : ℕ, c.Prime → 1 ≤ d → 1 ≤ m → ∃ p : ℕ, (∃ t : ℕ, p = c^t) ∧ d*(d+1) < p ∧
      ∀ h : ℕ, d*m*(2*d+1)*p^d ≤ h →
        ∃ (K : Type) (_ : Field K) (_ : Fintype K), CharP K c ∧ Fintype.card K = p^h ∧
        ∃ M : Matroid (Fin d → K), M.E = univ ∧
          (∀ S, M.Indep S ↔ LinearIndepOn K (fun x => ((1:K),x)) S) ∧
          simple M ∧ M.eRank.toNat = d+1 ∧ M.E.ncard = (p^d)^h ∧
          (p^d)^h ≤ (p^d-1)^h + nb M ∧
          (d*m-1)*max (density M) (parts M+1) ≤ m*nb M) := by
  intro free covers nb rooted parts density simple
  refine ⟨fun _ _ _ _ l s r => ⟨fun _ u => Gap.fixed_order s r u,
    fun B _ => Gap.ceiling s r l B⟩,?_,fun _ _ _ => Gap.example_family⟩
  intro K _ _ c t d h _ g q l
  let : Fact c.Prime := ⟨g⟩
  refine ⟨Gap.plane K d,rfl,fun _ => Gap.linear_iff,
    fun x _ y _ => Gap.simple x y,Gap.rank_whole K d,?_,?_⟩
  · rw [Gap.population,q,← pow_mul,mul_comm h d,pow_mul]
  exact fun k o u a => Gap.obstruction ⟨c,t,inferInstance,rfl⟩ q
    (Nat.pow_pos g.pos) l ⟨o,u,a⟩
