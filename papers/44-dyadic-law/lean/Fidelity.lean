module
public import DyadicLaw

@[expose] public section
noncomputable section
namespace Independent
open Finset Filter Topology

theorem equidistribution :
    let s := fun n : ℕ => n - Nat.log 2 (n+1)
    let r := fun n : ℕ => if n+2 = 2^(Nat.log 2 (n+1)+1) then (1:ℤ) else 0
    ∃ Ω : ∀ n : ℕ, Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ),
      (∀ n X, X ∈ Ω n ↔ ∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ n, #(Ω n) = 2^((n+1)^2)) ∧
      (∀ n, ∀ X ∈ Ω n, ∃ y : ℤ, X.permanent = 2^s n * (r n + 2*y)) ∧
      (∀ (n b k : ℕ) (a : ℤ), 0 < b → 32*b ≤ n →
        let q : ℕ := 2^k
        let H := (Ω n).filter (fun X => (2:ℤ)^(s n+1)*q ∣ X.permanent - 2^s n * (r n+2*a))
        |(q:ℝ) * #H - #(Ω n)| ≤ (#(Ω n):ℝ) *
          (2 / (Real.exp (2*(b:ℝ)/(q:ℝ)^2) - 1) + (q:ℝ)*n/2^b)) ∧
      ∀ (q k : ℕ → ℕ) (a : ℕ → ℤ), (∀ n, q n = 2^k n) →
        Tendsto (fun n : ℕ => (q n:ℝ)^2 / n) atTop (𝓝 0) →
        Tendsto (fun n =>
          let H := (Ω n).filter (fun X =>
            (2:ℤ)^(s n+1)*q n ∣ X.permanent - 2^s n * (r n + 2*a n))
          (q n:ℝ) * #H / #(Ω n) - 1) atTop (𝓝 0) := by
  exact ⟨Dyadic.sample,fun _ => Dyadic.sample_mem,Dyadic.sample_card,fun _ => Dyadic.lattice,
    fun _ _ k a hb hn => Dyadic.distribution (k:=k) rfl hb hn a,
    fun q k a => Dyadic.local_limit q a k⟩
