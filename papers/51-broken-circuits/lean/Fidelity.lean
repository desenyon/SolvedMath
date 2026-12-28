module
public import BrokenCircuit

@[expose] public section
noncomputable section
namespace Independent
open Set
open scoped Classical

abbrev Vec (d : ℕ) := Fin d → ZMod 2

theorem broken_circuit :
    ∃ P : (d : ℕ) → Matroid (Vec d),
    (∀ d, (P d).E = {x | x ≠ 0} ∧
      (∀ S, (P d).Indep S ↔ LinearIndepOn (ZMod 2) id S) ∧
      ∀ x ∈ (P d).E, ∀ y ∈ (P d).E, (P d).Indep {x,y}) ∧
    let free := fun (d : ℕ) (o : Vec d → ℕ) (B : Set (Vec d)) =>
      (P d).IsBase B ∧ ∀ C, (P d).IsCircuit C → ∀ x ∈ C,
         (∀ y ∈ C, o x ≤ o y) → ¬(C \ {x} ⊆ B)
    let covers := fun (d k : ℕ) (o : Vec d → ℕ) =>
      ∃ A : Fin k → Set (Vec d), (∀ i, free d o (A i)) ∧ ∀ x ∈ (P d).E, ∃ i, x ∈ A i
    let nb := fun d => sInf {k | ∃ o : Vec d → ℕ, InjOn o (P d).E ∧ covers d k o}
    let rooted := fun d (B : Set (Vec d)) =>
      sInf {k | ∃ o : Vec d → ℕ, InjOn o (P d).E ∧
        (∀ x ∈ B, ∀ y ∈ (P d).E \ B, o x < o y) ∧ covers d k o}
    let parts := fun d => sInf {k : ℕ | ∃ A : Fin k → Set (Vec d),
      (∀ i, (P d).Indep (A i)) ∧ ∀ x ∈ (P d).E, ∃ i, x ∈ A i}
    let density := fun d => sInf {k : ℕ | ∀ S ⊆ (P d).E, 2 ≤ ((P d).eRk S).toNat →
      S.ncard ≤ 1 + k*(((P d).eRk S).toNat - 1)}
    ((P 7).eRank.toNat = 7 ∧ (P 7).E.ncard = 127 ∧ density 7 = 21 ∧ parts 7 ≤ 22 ∧
      25 ≤ nb 7 ∧ density 7 < nb 7 ∧
      ∀ B, (P 7).IsBase B → max (density 7) (parts 7+1) < rooted 7 B) ∧
    (∀ d t k : ℕ, t < d → ∀ o, InjOn o (P d).E → covers d k o →
      2^d ≤ 1 + (∑ j ∈ Finset.range (t+1), Nat.choose d j) + k*(d-(t+1))) ∧
    (∀ d m : ℕ, 2 ≤ m → 4*m^3 ≤ d →
      2*(m-1)^2*max (density d) (parts d+1) ≤ (m+1)^2*nb d) ∧
    (∀ d r : ℕ, 1 ≤ r → 2048*r^3 ≤ d →
      (2*r-1)*max (density d) (parts d+1) ≤ r*nb d) ∧
    (∀ d r n : ℕ, d = r+r+n+r → ∀ B, (P d).IsBase B →
      ∃ k, (∃ o : Vec d → ℕ, InjOn o (P d).E ∧
        (∀ x ∈ B, ∀ y ∈ (P d).E \ B, o x < o y) ∧ covers d k o) ∧
      (n+1)*k ≤ 2*2^d + (n+1)*(3*2^(r+r+n)+2^(r+r+r))) ∧
    (∀ d m : ℕ, 2 ≤ m → 2048*m^3 ≤ d →
      (2*m-1)*2^d ≤ m*d*nb d ∧
      ∀ B, (P d).IsBase B →
        m*d*rooted d B ≤ (2*m+1)*2^d ∧
        m*rooted d B ≤ (2*m+1)*density d) ∧
    (∀ d, ∀ B, (P d).IsBase B → nb d ≤ rooted d B) := by
  refine ⟨fun d => Binary.geom (Vec d),fun d =>
    ⟨Binary.ground (Vec d),fun _ => Binary.linear_iff,Binary.geom_simple d⟩,?_⟩
  intro free covers nb rooted parts density
  exact ⟨Binary.separation.2,fun _ _ _ t o a b => Binary.profile ⟨o,a,b⟩ t,
    fun _ _ => Binary.gap,fun _ _ => Binary.near_double,
    fun _ _ _ q _ p => Binary.construct p q,fun _ _ => Binary.sharp,
    fun d B _ => Binary.rooted_ge d B⟩
