module
public import K.Amplify

@[expose] public section
noncomputable section
namespace Orbit
open Matrix Filter
open scoped Kronecker ComplexOrder Topology ComplexConjugate
variable {n : ℕ}

theorem is_real {P Q : Sq n} (h : P.PosSemidef) (g : Q.PosSemidef) :
    (P ⊗ₖ Q).permanent = ↑(P ⊗ₖ Q).permanent.re := by
  have e : conj (P ⊗ₖ Q).permanent = (P ⊗ₖ Q).permanent := by
    conv_rhs => rw [←permanent_transpose]
    simp only [permanent,_root_.map_sum,map_prod,transpose_apply]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    simp only [kroneckerMap_apply,map_mul,←Complex.star_def,h.1.apply,g.1.apply]
  exact (Complex.conj_eq_iff_re.mp e).symm

def ridge (P : Sq n) (t : ℝ) : Sq n := P + t • (1 : Sq n)
def plain (P : Sq n) := (P ⊗ₖ P).permanent.re
def twisted (P : Sq n) := (Pᵀ ⊗ₖ P).permanent.re

theorem plain_cont (P : Sq n) : Continuous (fun t => plain (ridge P t)) := by
  simp only [plain,ridge,permanent,kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply]
  fun_prop

theorem twist_cont (P : Sq n) : Continuous (fun t => twisted (ridge P t)) := by
  simp only [twisted,ridge,permanent,kroneckerMap_apply,transpose_apply,Matrix.add_apply,Matrix.smul_apply]
  fun_prop

theorem strict_seed (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (M : Sq d), 0 < d ∧ M.PosDef ∧
      0 < plain M ∧ 0 < twisted M ∧ plain M < ε * twisted M := by
  obtain ⟨d,P,hd,hP,a,b,c⟩ := tiny ε he
  have e : ridge P 0 = P := by simp [ridge]
  have u := (plain_cont P).continuousAt (x:=0)
  have v := (twist_cont P).continuousAt (x:=0)
  have a' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < plain (ridge P t) :=
    continuousAt_const.eventually_lt u (by rw [e];exact a)
  have b' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < twisted (ridge P t) :=
    continuousAt_const.eventually_lt v (by rw [e];exact b)
  have c' : ∀ᶠ t in 𝓝 (0:ℝ), plain (ridge P t) < ε * twisted (ridge P t) :=
    u.eventually_lt (continuousAt_const.mul v) (by simp only [e]; exact c)
  have z : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (z.and ((a'.and (b'.and c')).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,ridge P t,hd,PosDef.posSemidef_add hP (PosDef.one.smul ht),ht'⟩

theorem chiral_failure (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (M : Sq d) (s t : ℝ), 0 < d ∧ M.PosDef ∧
      (M ⊗ₖ M).permanent = ↑s ∧ (Mᵀ ⊗ₖ M).permanent = ↑t ∧
      0 < s ∧ 0 < t ∧ s < ε * t := by
  obtain ⟨d,M,hd,h,a⟩ := strict_seed ε he
  exact ⟨d,M,plain M,twisted M,hd,h,is_real h.posSemidef h.posSemidef,
    is_real h.posSemidef.transpose h.posSemidef,a⟩

end Orbit
