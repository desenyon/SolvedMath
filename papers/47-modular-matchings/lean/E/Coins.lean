module
public import E.Square

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

theorem suitable_mod {r q : ℕ} [NeZero q] (h : r = 0 → Odd q) : Suitable r (ZMod q) := by
  intro W hw
  constructor
  · intro t
    apply hw
    apply top_unique
    intro a _
    have u := W.nsmul_mem t a.val
    rwa [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at u
  intro hr z hz
  have v : q • z = 0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective W z
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  obtain ⟨k,hk⟩ := h hr
  have w : (2*k+1) • z = 0 := (congrArg (fun n : ℕ => n • z) hk.symm).trans v
  rwa [add_smul,mul_comm,mul_smul,two_smul,hz,smul_zero,zero_add,one_smul] at w

variable {I : Type} [Fintype I] [DecidableEq I]
theorem on_set (s : Finset I) (g : ↥s → ℝ) :
    (∏ i, if h : i ∈ s then g ⟨i,h⟩ else 1) = ∏ i, g i := by
  rw [← prod_subset (subset_univ s) (fun i _ hi => dite_eq_right hi)]
  exact prod_dite_of_true (fun i hi => hi) _ _

theorem restrict_mass (p : I → Dist Bool) (s : Finset I) (H : ↥s → Bool) :
    mass (joint p) (fun x i => x i.val) H = ∏ i, (p i.val).wt (H i) := by
  let f (i : I) (b : Bool) := if h : i ∈ s then ind (b = H ⟨i,h⟩) else 1
  calc
    _ = avg (joint p) (fun x => ∏ i, f i (x i)) := by
      apply avg_eq
      intro x
      rw [ind_prod]
      exact (on_set s (fun i => ind (x i.val = H i))).symm
    _ = _ := by
      rw [joint_prod p f,← on_set s (fun i => (p i.val).wt (H i))]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ s
      · simp only [f,dite_eq_left h]
        exact mass_id (p i) (H ⟨i,h⟩)
      simp only [f,dite_eq_right h,avg_const]

def coin (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : Dist Bool where
  wt b := if b then p else 1-p
  pos _ := by split;exact h.1;exact sub_nonneg.mpr h.2
  total := by rw [Fintype.sum_bool];simp

variable (R : Type) [CommRing R] [Fintype R]

def bit (b : Bool) : R := if b then 1 else 0

def law (p : Dist Bool) : Dist R where
  wt := mass p (bit R)
  pos _ := pr_nonneg _ _
  total := pr_label _ _

theorem coin_allowed [Nontrivial R] (M : Mix) (p : Dist Bool)
    (h : ∀ b, size R * M.t ≤ p.wt b) : Allowed M (law R p) := by
  have e (b : Bool) : (law R p).wt (bit R b) = p.wt b := by
    change mass p (bit R) (bit R b) = _
    rw [← mass_id p (b)]
    apply pr_eq
    intro x
    cases b <;> cases x <;> simp [bit]
  apply le_trans _ (single_le_sum
    (f:=fun a => min ((law R p).wt a) ((law R p).wt (a+1)))
    (fun a _ => le_min ((law R p).pos _) ((law R p).pos _)) (mem_univ 0))
  rw [zero_add]
  exact le_min ((h false).trans_eq (e false).symm) ((h true).trans_eq (e true).symm)
