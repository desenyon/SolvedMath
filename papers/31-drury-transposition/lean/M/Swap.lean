module
public import M.Circular
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace Modulus
open Finset MeasureTheory Real
open scoped ComplexConjugate

variable {D : Type} [Fintype D]

def observe (v z : D → ℂ) := ∑ d, v d * z d
def normalized (v : D → ℂ) := ∑ d, conj (v d)*v d = 1

@[fun_prop] theorem observe_cont (v : D → ℂ) : Continuous (observe v) := by
  unfold observe; fun_prop

def shuttle (v : D → ℂ) (p : (D → ℂ) × ℂ) : (D → ℂ) × ℂ :=
  (fun d => p.1 d + conj (v d)*(p.2-observe v p.1), observe v p.1)

def shuttleMap (v : D → ℂ) : ((D → ℂ) × ℂ) →ₗ[ℝ] ((D → ℂ) × ℂ) where
  toFun := shuttle v
  map_add' p q := by
    have e : observe v (p.1+q.1) = observe v p.1 + observe v q.1 := by
      simp [observe,mul_add,sum_add_distrib]
    apply Prod.ext
    · funext d
      simp only [shuttle,Prod.fst_add,Prod.snd_add,Pi.add_apply,e]; ring
    · exact e
  map_smul' r p := by
    have e : observe v (r • p.1) = (r:ℂ) * observe v p.1 := by
      simp only [observe,Pi.smul_apply,Complex.real_smul,mul_sum]
      apply sum_congr rfl; intros; ring
    apply Prod.ext
    · funext d
      simp only [shuttle,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Complex.real_smul,
        RingHom.id_apply,e]; ring
    · simpa [shuttle,Complex.real_smul] using e

variable {v : D → ℂ}

theorem observe_shuttle (hv : normalized v) (p : (D → ℂ) × ℂ) :
    observe v (shuttle v p).1 = p.2 := by
  have h : ∑ d, v d * conj (v d) = 1 := by simpa [mul_comm,normalized] using hv
  simp only [shuttle,observe,mul_add,←mul_assoc,sum_add_distrib,←sum_mul,h,one_mul]
  ring

theorem shuttle_inv (hv : normalized v) : Function.Involutive (shuttle v) := by
  intro p
  apply Prod.ext
  · funext d
    change (shuttle v p).1 d + conj (v d)*((shuttle v p).2-observe v (shuttle v p).1) = _
    rw [observe_shuttle hv]
    dsimp [shuttle]; ring
  exact observe_shuttle hv p

theorem vector_energy (hv : normalized v) (z : D → ℂ) (t : ℂ) :
    ∑ d, ‖z d + conj (v d)*t‖^2 =
      ∑ d, ‖z d‖^2 + ‖t‖^2 + 2 * (observe v z * conj t).re := by
  have h : ∑ d, ‖v d‖^2 = 1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_one]
    simpa [mul_comm,normalized] using hv
  have e : ∑ d, (z d * conj (conj (v d)*t)).re = (observe v z * conj t).re := by
    simp only [observe,sum_mul,Complex.re_sum,map_mul,starRingEnd_self_apply]
    apply sum_congr rfl
    intros; congr 1; ring
  simp only [Complex.sq_norm,Complex.normSq_add]
  simp only [←Complex.sq_norm,norm_mul,
    Complex.norm_conj,mul_pow,sum_add_distrib,←sum_mul,←mul_sum,e,h,one_mul]

theorem shuttle_energy (hv : normalized v) (p : (D → ℂ) × ℂ) :
    (∑ d, ‖(shuttle v p).1 d‖^2) + ‖(shuttle v p).2‖^2 =
      (∑ d, ‖p.1 d‖^2) + ‖p.2‖^2 := by
  dsimp only [shuttle]
  rw [vector_energy hv]
  simp only [Complex.sq_norm,Complex.normSq_sub,map_sub,mul_sub,Complex.mul_conj,
    Complex.sub_re,Complex.ofReal_re]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end Modulus
