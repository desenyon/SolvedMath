module
public import K.Align
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
variable {m n : ℕ}

def spike (u v : Fin n → ℂ) : Sq n →ₗ[ℂ] Sq n := sand (vecMulVec u (star v))

theorem spike_comp (u v : Fin n → ℂ) (U V : Rect m n) :
    compMap (spike u v) U V = spike (U *ᵥ u) (V *ᵥ v) := by
  have h : U * vecMulVec u (star v) * Vᴴ = vecMulVec (U *ᵥ u) (star (V *ᵥ v)) := by
    rw [mul_vecMulVec,vecMulVec_mul,star_mulVec]
  rw [spike,spike,←h]
  apply LinearMap.ext
  intro X
  simp only [compMap,sand,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem comp_add (H G : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) :
    compMap (H+G) U V = compMap H U V + compMap G U V := by
  apply LinearMap.ext
  intro X
  simp only [compMap,LinearMap.comp_apply,LinearMap.add_apply,map_add]

theorem comp_scale (H : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) (t : ℂ) :
    compMap (t • H) U V = t • compMap H U V := by
  apply LinearMap.ext
  intro X
  simp only [compMap,LinearMap.comp_apply,LinearMap.smul_apply,map_smul]

theorem spike_entry (u v : Fin n → ℂ) (a b i j : Fin n) :
    coeff (spike u v) a b i j = u i * star (v a) * star (u j * star (v b)) := by
  exact sand_single (vecMulVec u (star v)) a b i j

def proj (f : Fin m → Fin n) : Rect m n := of fun i j => if f i = j then 1 else 0

theorem proj_entry (H : Sq n →ₗ[ℂ] Sq n) (f g : Fin m → Fin n) (a b i j : Fin m) :
    coeff (compMap H (proj f) (proj g)) a b i j = coeff H (g a) (g b) (f i) (f j) := by
  rw [comp_coef]
  simp [proj,bars]

theorem gm_point (H : Sq (n+1) →ₗ[ℂ] Sq (n+1)) (t : ℂ) :
    gamma (coeff (H + t • spike (axis n) (axis n))) =
    gamma (coeff H) +
    t * gamma (coeff (compMap H (proj Fin.succ) (proj Fin.succ))) := by
  let A := H + t • spike (axis n) (axis n)
  have add (a b i j : Fin (n+1)) :
      coeff A a b i j = coeff H a b i j + t * coeff (spike (axis n) (axis n)) a b i j := by
    rfl
  have r (b i j : Fin (n+1)) :
      (fun a u v w : Fin n => coeff A a.succ (jump b u) (jump i v) (jump j w)) =
      (fun a u v w : Fin n => coeff H a.succ (jump b u) (jump i v) (jump j w)) := by
    funext a u v w
    simp [add,spike_entry,axis,Pi.single_apply]
  have z : (fun a u v w : Fin n => coeff H a.succ (jump 0 u) (jump 0 v) (jump 0 w)) =
       coeff (compMap H (proj Fin.succ) (proj Fin.succ)) := by
    funext a u v w
    simp [proj_entry,jump]
  change gamma (coeff A) = _
  rw [gamma_step,gamma_step (coeff H)]
  simp only [r]
  simp only [add,mul_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · rw [sum_eq_single 0]
      · rw [z]; simp [spike_entry,axis,eps]
      · intro j _ hj; simp [spike_entry,axis,hj]
      · simp
    · intro i _ hi; simp [spike_entry,axis,Pi.single_apply,hi]
    · simp
  · intro b _ hb; simp [spike_entry,axis,Pi.single_apply,hb]
  · simp
end Slice
