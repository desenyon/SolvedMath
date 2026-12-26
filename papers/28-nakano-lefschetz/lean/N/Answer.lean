module
public import N.Test
public import N.Pairing
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace Nakano
open Matrix
variable {A B C S X : Form}

theorem hermitian_kernel (h : Positive A B C) (g : Positive A Bᴴ C)
    (hx : lef A B C X = 0) (her : X.IsHermitian) : X = 0 := by
  obtain ⟨T,ht⟩ := normalize (first h)
  have hy : (act T X).IsHermitian := by
    show (act T X)ᴴ = _
    simp [act,her.eq,Matrix.mul_assoc]
  obtain ⟨U,hu,hd⟩ := spectral hy
  let S := T*U
  have ha : act S A = 1 := by
    rw [show S = T*U from rfl,←act_act,ht,act,Matrix.mul_one,hu]
  have hs := unit_det ha
  have pa := transform h hs
  have pb := transform g hs
  have px := act_kernel hx hs
  have hb : (act S B)ᴴ = act S Bᴴ := by simp [act,Matrix.mul_assoc]
  rw [ha] at pa pb px
  rw [←hb] at pb
  rw [act_act] at hd
  rw [hd] at px
  have hz := diagonal_zero pa pb _ px
  have e : act S X = 0 := by
    rw [hd,hz]
    simp
  have hin := congrArg (act S⁻¹) e
  rw [act_act,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)] at hin
  simpa [act] using hin

theorem trivial_kernel (h : Positive A B C) (g : Positive A Bᴴ C)
    (hx : lef A B C X = 0) : X = 0 := by
  have hs := star_kernel h hx
  have he : X + Xᴴ = 0 :=
    hermitian_kernel h g (by rw [map_add,hx,hs,add_zero]) (by
      show (X + Xᴴ)ᴴ = _; simp [add_comm])
  have hf : Complex.I • (X - Xᴴ) = 0 :=
    hermitian_kernel h g (by rw [map_smul,map_sub,hx,hs,sub_zero,smul_zero]) (by
      show (Complex.I • (X - Xᴴ))ᴴ = _
      simp [←smul_neg])
  have hz := sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_left Complex.I_ne_zero)
  rw [←hz,←two_smul ℂ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem answer (h : Positive A B C) (g : Positive A Bᴴ C) :
    Function.Bijective (lef A B C) := by
  have hi : Function.Injective (lef A B C) := by
    intro X Y e
    exact sub_eq_zero.mp (trivial_kernel h g (by rw [map_sub,e,sub_self]))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp) : Function.Injective (lef A B C) ↔ _).mp hi⟩
end Nakano
