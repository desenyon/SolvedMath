module
public import QP.Reality
public import QP.Family
@[expose] public section
noncomputable section
namespace QP
open Matrix Finset Filter Topology
open scoped ComplexOrder

variable {n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

def white (n : ℕ) : Sq n →ₗ[ℂ] Sq n where
  toFun X := (X.trace / (n:ℂ)) • (1 : Sq n)
  map_add' A B := by rw [trace_add,add_div,add_smul]
  map_smul' c X := by simp [smul_smul,mul_div_assoc]

def blend (H : Sq n →ₗ[ℂ] Sq n) (t : ℝ) : Sq n →ₗ[ℂ] Sq n :=
  (t:ℂ) • white n + (1-(t:ℂ)) • H

def StrictlyPositive (H : Sq n →ₗ[ℂ] Sq n) : Prop :=
  ∀ A : Sq n, A.PosSemidef → A ≠ 0 → (H A).PosDef

theorem blend_strict (hn : 0 < n) (h : bistochastic H) {t : ℝ} (ht : 0 < t) (hl : t < 1) :
    StrictlyPositive (blend H t) := by
  intro A ha hz
  have htr : 0 < A.trace := lt_of_le_of_ne ha.trace_nonneg (Ne.symm (mt ha.trace_eq_zero_iff.mp hz))
  have hn' : (0:ℂ) < n := by exact_mod_cast hn
  have ht' : (0:ℂ) < t := by exact_mod_cast ht
  have hl' : (t:ℂ) < 1 := by exact_mod_cast hl
  exact (((PosDef.one (n:=Fin n)).smul (div_pos htr hn')).smul ht').add_posSemidef
    ((h.1 A ha).smul (sub_nonneg.mpr hl'.le))

theorem blend_balanced (hn : 0 < n) (h : bistochastic H) {t : ℝ} (ht : 0 < t) (hl : t < 1) :
    bistochastic (blend H t) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_,?_,?_⟩
  · intro A ha
    by_cases hz : A = 0
    · rw [hz,map_zero]; exact PosSemidef.zero
    exact (blend_strict hn h ht hl A ha hz).posSemidef
  · have hw : white n 1 = 1 := by
      change ((1 : Sq n).trace / (n:ℂ)) • (1 : Sq n) = _
      rw [trace_one,Fintype.card_fin,div_self hn',one_smul]
    rw [blend,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hw,h.2.1,
      ←add_smul,add_sub_cancel,one_smul]
  · intro X
    have hw : (white n X).trace = X.trace := by
      change ((X.trace / (n:ℂ)) • (1 : Sq n)).trace = _
      rw [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,div_mul_cancel₀ _ hn']
    rw [blend,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      trace_add,trace_smul,trace_smul,hw,h.2.2,smul_eq_mul,smul_eq_mul]
    ring

theorem blend_continuous (H : Sq n →ₗ[ℂ] Sq n) :
    Continuous (fun t => (phi (blend H t)).re) := by
  simp only [phi_gamma,gamma,coeff,blend,LinearMap.add_apply,LinearMap.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

theorem strict_negative (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : Sq n →ₗ[ℂ] Sq n, bistochastic G ∧ StrictlyPositive G ∧ phi G < 0 := by
  obtain ⟨H,h,_,hneg⟩ := all_dimensions n hn
  have e : blend H 0 = H := by simp [blend]
  have h0 : (phi (blend H 0)).re < 0 := by rw [e]; exact (Complex.lt_def.mp hneg).1
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), (phi (blend H t)).re < 0 :=
    (blend_continuous H).continuousAt.eventually_lt continuousAt_const h0
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hb1 : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 := gt_mem_nhds zero_lt_one
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), (phi (blend H t)).re < 0 ∧ 0 < t ∧ t < 1 :=
    (hm.filter_mono nhdsWithin_le_nhds).and
      (ha.and (hb1.filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht,hp,hl⟩ := hv.exists
  have hn' : 0 < n := by omega
  have hb := blend_balanced hn' h hp hl
  exact ⟨_,hb,blend_strict hn' h hp hl,Complex.lt_def.mpr ⟨ht,phi_real hb⟩⟩
end QP
