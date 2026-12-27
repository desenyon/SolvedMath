module
public import M.Bound
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Bases
open Module Finset Equiv Matrix
open scoped ComplexOrder
variable {K G T V : Type} [Fintype K] [DecidableEq K] [Fintype G] [Group G] [Fintype T]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

def character (ρ : G →* Module.End ℂ V) (g : G) := LinearMap.trace ℂ V (ρ g)

omit [Fintype G] in
theorem character_identity (ρ : G →* Module.End ℂ V) : character ρ 1 = finrank ℂ V := by
  rw [character,map_one,LinearMap.trace_one]

theorem eigen_unit (ρ : G →* Module.End ℂ V) (g : G) (z : ℂ)
    (hz : z ∈ (ρ g).charpoly.roots) : ‖z‖ = 1 := by
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) z).mpr
    ((Polynomial.mem_roots (ρ g).charpoly_monic.ne_zero).mp hz)
  have he := h.pow (Fintype.card G)
  rw [←map_pow,pow_card_eq_one,map_one] at he
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have eq : z ^ Fintype.card G = 1 := by
    apply smul_left_injective ℂ hv.2
    change _ • v = (1:ℂ) • v
    rw [←hv.apply_eq_smul,Module.End.one_apply,one_smul]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_ne_zero (α:=G))).mp
  rw [←norm_pow,eq,norm_one,one_pow]

theorem trace_bound (ρ : G →* Module.End ℂ V) (g : G) :
    ‖character ρ g‖ ≤ (finrank ℂ V:ℝ) := by
  rw [character,Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply le_trans (norm_multiset_sum_le _)
  have h : (ρ g).charpoly.roots.map (fun x => ‖x‖) =
      (ρ g).charpoly.roots.map (fun _ => (1:ℝ)) :=
    Multiset.map_congr rfl (eigen_unit ρ g)
  rw [h,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one]
  exact_mod_cast (Polynomial.card_roots' _).trans_eq (ρ g).charpoly_natDegree

def gmf (A : Matrix K K ℂ) (c : G → Perm K) (χ : G → ℂ) :=
  ∑ g, χ g * ∏ i, A i (c g i)

theorem gmf_bound {A : Matrix K K ℂ} (ha : A.PosSemidef)
    (c : G → Perm K) (ρ : G →* Module.End ℂ V) :
    ‖gmf A c (character ρ)‖ ≤ (finrank ℂ V:ℝ) * absSum A c := by
  obtain ⟨W,rfl⟩ := factor_psd ha
  rw [absSum,mul_sum,gmf]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro g _
  rw [norm_mul,norm_prod]
  refine mul_le_mul (trace_bound ρ g) ?_ (by positivity) (by positivity)
  exact le_of_eq (prod_congr rfl fun i _ => (norm_reverse W i (c g i)).symm)

end Bases
