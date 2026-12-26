module
public import K.Minor
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
abbrev I := Fin 3
abbrev J := Fin 4

theorem exp3 (U : Rect 3 4) (F : I → I → J → I → ℂ) :
    gamma (fun a b i j => ∑ u, U i u * F a b u j) =
      ∑ r, minor U r * gamma (fun a b i j => F a b (drop r i) j) := by
  rw [gm_det]
  have h (σ τ : P 3) :
      (Matrix.of fun i a => ∑ u, U i u * F a (σ a) u (τ a)).det =
      ∑ r, minor U r * (Matrix.of fun i a => F a (σ a) (drop r i) (τ a)).det := by
    exact minors U (Matrix.of fun u a => F a (σ a) u (τ a))
  simp only [h,gm_det,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext σ; rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  apply sum_congr rfl
  intro r _
  ring

theorem exp4 (U : Rect 3 4) (F : I → I → I → J → ℂ) :
    gamma (fun a b i j => ∑ u, U j u * F a b i u) =
      ∑ r, minor U r * gamma (fun a b i j => F a b i (drop r j)) := by
  rw [←gm_swap,exp3 U (fun a b u j => F a b j u)]
  apply sum_congr rfl
  intro r _
  rw [←gm_swap (fun a b i j => F a b i (drop r j))]

theorem exp1 (U : Rect 3 4) (F : J → I → I → I → ℂ) :
    gamma (fun a b i j => ∑ u, U a u * F u b i j) =
      ∑ r, minor U r * gamma (fun a b i j => F (drop r a) b i j) := by
  rw [←gm_trans,exp3 U (fun a b u j => F u j a b)]
  apply sum_congr rfl
  intro r _
  rw [←gm_trans (fun a b i j => F (drop r a) b i j)]

theorem exp2 (U : Rect 3 4) (F : I → J → I → I → ℂ) :
    gamma (fun a b i j => ∑ u, U b u * F a u i j) =
      ∑ r, minor U r * gamma (fun a b i j => F a (drop r b) i j) := by
  rw [←gm_trans,exp4 U (fun a b i u => F i u a b)]
  apply sum_congr rfl
  intro r _
  rw [←gm_trans (fun a b i j => F a (drop r b) i j)]
end Slice
