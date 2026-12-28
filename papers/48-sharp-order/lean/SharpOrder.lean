module
public import E.Lower
public import E.Law

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

theorem rect_count (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    beta F n m =
      ((univ.filter (fun X : Matrix (Fin n) (Fin m) F =>
        ∀ r : Fin m ↪ Fin n, (X.submatrix r id).permanent = 0)).card:ℝ) /
        size F^(n*m) := by
  let f (X : Matrix (Fin n) (Fin m) F) :=
    ∀ r : Fin m ↪ Fin n, (X.submatrix r id).permanent = 0
  have w : size (Matrix (Fin n) (Fin m) F) = size F ^ (n*m) := by
    rw [size,← Fintype.card_congr Matrix.of,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← pow_mul,Nat.mul_comm]
    rfl
  let e : Arr F n m ≃ Matrix (Fin n) (Fin m) F :=
    ⟨fun A => Matrix.of (tr A), fun X j i => X i j, fun _ => rfl, fun _ => rfl⟩
  rw [← w,← av_count f,av_via e,beta]
  apply av_eq
  intro A
  congr 1
  apply propext
  have g (r : Fin m ↪ Fin n) :
      ((e A).submatrix r id).permanent = minor A r :=
    pm_tr (fun j i => A j (r i))
  simp only [f,g]
  exact ⟨fun h r => h r r.injective,fun h r hr => h ⟨r,hr⟩⟩

theorem uniform_order (odd : (2:F) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
    (∀ n m : ℕ, m<n → (m:ℝ)/2 ≤ Nbeta F n m ∧ Nbeta F n m ≤ C*m) ∧
    (∀ n : ℕ, 2≤n → ∀ a : F, (n:ℝ)/(4*size F) ≤ size F^n * |law n a - 1/size F| ∧
      size F^n * |law n a - 1/size F| ≤ C*n) := by
  obtain ⟨C,p,g⟩ := uniform_upper odd
  refine ⟨C,p,fun n m h => ⟨uniform_lower F n m h.le,g n m h⟩,?_⟩
  intro n hn a
  have t := size_pos F
  have r : 2*(1/size F) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ t]
    linarith [size_ge F]
  have z : 1/size F ≤ |ind (a=0)-1/size F| ∧ |ind (a=0)-1/size F| ≤ 1 := by
    by_cases h : a=0
    · rw [yes h,abs_of_nonneg (by linarith : 0≤1-1/size F)]
      constructor <;> linarith [show 0 < 1/size F by positivity]
    rw [no h,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0≤1/size F)]
    constructor <;> linarith
  rw [law_exact _ (by omega),abs_mul,abs_of_nonneg (beta_nonneg _ _ _),← mul_assoc,← Nbeta]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left z.1 (Nbeta_nonneg F n (n-1)))
    have v := uniform_lower F n (n-1) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at v
    field_simp
    linarith [show (2:ℝ)≤n by exact_mod_cast hn]
  exact (mul_le_of_le_one_right (Nbeta_nonneg _ _ _) z.2).trans ((g n (n-1) (by omega)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) p.le))
