module
public import N.Ceiling

@[expose] public section
noncomputable section
namespace Gap
open Set
open scoped Classical

variable {V : Type}

theorem extend {M : Matroid V} {S I : Set V} {k : ℕ} (h : M.Indep I)
    (l : Layers M (S \ I) k) : Layers M S (k+1) := by
  obtain ⟨A,a,b⟩ := l
  refine ⟨Fin.cons I A,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => simpa using a j
  intro x hx
  by_cases e : x ∈ I
  · exact ⟨0,e⟩
  obtain ⟨i,g⟩ := b x ⟨hx,e⟩
  exact ⟨i.succ,by simpa using g⟩

variable {K : Type} [Field K] [Fintype K] {d : ℕ} {S : Set (Vec K d)}

theorem small_cover (k : ℕ) (h : S.ncard ≤ k) : Layers (plane K d) S k := by
  induction k generalizing S with
  | zero =>
    have p := (ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero h)
    subst S
    exact ⟨Fin.elim0,fun i => i.elim0,fun _ q => q.elim⟩
  | succ k ih =>
    by_cases g : S.Nonempty
    · obtain ⟨x,hx⟩ := g
      have f : (plane K d).Indep {x} := by simpa using simple x x
      apply extend f
      apply ih
      rw [ncard_sdiff_singleton_of_mem hx]
      omega
    have t : S = ∅ := not_nonempty_iff_eq_empty.mp g
    subst S
    exact ⟨fun _ => ∅,fun _ => (plane K d).empty_indep,fun _ a => a.elim⟩

theorem greedy (a b : ℕ) (v : ∀ U : Set (Vec K d), ((plane K d).eRk U).toNat ≤ d → U.ncard ≤ b)
    (h : S.ncard ≤ a*(d+1)+b) : Layers (plane K d) S (a+b) := by
  induction a generalizing S with
  | zero =>
    rw [zero_add]
    exact small_cover _ (by simpa using h)
  | succ a ih =>
    rw [Nat.succ_add]
    obtain ⟨I,t⟩ := (plane K d).exists_isBasis S (subset_univ _)
    apply extend t.indep
    apply ih
    have e := Set.ncard_sdiff_add_ncard_of_subset t.subset
    rw [Nat.succ_mul] at h
    by_cases l : I.ncard ≤ d
    · have g := v S (by rw [t.eRk_eq_encard];exact l)
      omega
    omega

def size (K : Type) [Fintype K] (d : ℕ) := (Fintype.card K)^d

theorem economical (l : 1 ≤ d) (w : d*(d+1) < Fintype.card K) :
    d * max (density (plane K d)) (dec (plane K d)+1) ≤ size K d + 2*d := by
  let N := size K d
  let M := plane K d
  let a := N/(d+1)+1
  let b := N/(d*(d+1))
  have t : 0 < d*(d+1) := by positivity
  have p : N < a*(d+1) := by rw [mul_comm];exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  have h (S : Set (Vec K d)) (z : (M.eRk S).toNat ≤ d) : S.ncard ≤ b := by
    apply (Nat.le_div_iff_mul_le t).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show d*(d+1) ≤ Fintype.card K-1 by omega)).trans (small_flat S z)
  have y : dec M ≤ a+b := by
    apply Nat.sInf_le (s:={i | Layers M M.E i})
    apply greedy _ _ h
    rw [population]
    exact p.le.trans (Nat.le_add_right _ _)
  have z : density M ≤ N/d+1 := by
    apply Nat.sInf_le (s:={i | Density M i})
    intro S s g
    have f := Nat.lt_mul_div_succ N (show 0 < d from l)
    by_cases u : (M.eRk S).toNat ≤ d
    · have v := h S u
      have i : b ≤ N/d := Nat.div_le_div_left (by nlinarith : d ≤ d*(d+1)) l
      have r := Nat.mul_le_mul_left (N/d+1) (show 1 ≤ (M.eRk S).toNat-1 by omega)
      rw [mul_one] at r
      omega
    have r := Nat.mul_le_mul_left (N/d+1) (show d ≤ (M.eRk S).toNat-1 by omega)
    have j : S.ncard ≤ N := (ncard_le_ncard s).trans_eq (population K d)
    rw [mul_comm d] at f
    omega
  have c : d*(N/(d+1)+b) ≤ N := by
    apply le_of_mul_le_mul_left _ (Nat.succ_pos d)
    have g := Nat.mul_le_mul_left d (Nat.mul_div_le N (d+1))
    have j : d*(d+1)*b ≤ N := Nat.mul_div_le _ _
    linarith
  rcases max_choice (density M) (dec M+1) with t|t <;> rw [t]
  · have q := Nat.mul_le_mul_left d z
    rw [Nat.mul_succ] at q
    exact q.trans (by change _ ≤ N + 2*d;have := Nat.mul_div_le N d;omega)
  · have q := Nat.mul_le_mul_left d (Nat.succ_le_succ y)
    apply q.trans
    change d*(N/(d+1)+1+b+1) ≤ N+2*d
    linarith
