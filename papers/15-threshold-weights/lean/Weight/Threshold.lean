module

public import Weight.Construction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

inductive Kind
  | sign
  | exact

def Reads (k : Kind) (f : (V → Bool) → Prop) (p : (V → Bool) → ℝ) : Prop :=
  match k with
  | .sign => ∀ x, (f x → 0 < p x) ∧ (¬ f x → p x < 0)
  | .exact => ∀ x, f x ↔ p x = 0

def iev (c : Idx V d → ℤ) := eval V d fun i => (c i : ℝ)

def Hard (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) (k : Kind) (L : ℝ) : Prop :=
  ∃ (f : (V → Bool) → Prop) (p : (V → Bool) → ℝ), p ∈ Poly V d ∧ Reads k f p ∧
    ∀ c : Idx V d → ℤ, Reads k f (iev c) → ∃ x, L ≤ |iev c x|

theorem eval_apply (c : Idx V d → ℝ) (x : V → Bool) :
    eval V d c x = ∑ i, c i * mon i.val x := rfl

omit [Fintype V] [DecidableEq V] in
theorem mon_bit (s : Finset V) (x : V → Bool) : mon s x = 0 ∨ mon s x = 1 := by
  simp only [mon,bit,prod_boole]
  split <;> simp

theorem iev_mem (c : Idx V d → ℤ) : iev c ∈ Poly V d := ⟨_,rfl⟩

theorem iev_int (c : Idx V d → ℤ) (x : V → Bool) : ∃ z : ℤ, iev c x = z := by
  refine ⟨∑ i, if mon i.val x = 1 then c i else 0,?_⟩
  rw [iev,eval_apply,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rcases mon_bit i.val x with h|h <;> simp [h]

theorem iev_gap (c : Idx V d → ℤ) (x : V → Bool) (h : iev c x ≠ 0) : 1 ≤ |iev c x| := by
  obtain ⟨z,hz⟩ := iev_int c x
  rw [hz] at h ⊢
  exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast h)

theorem formula {s : Finset (V → Bool)} (hc : s.card = Fintype.card (Idx V d))
    (hf : Free (Poly V d) s) (x : V → Bool) :
    ∃ w : ↥s → ℝ, ∀ p ∈ Poly V d, p x = ∑ i : ↥s, w i * p i.val := by
  let R : (Idx V d → ℝ) →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun a i => eval V d a i.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hs : Function.Surjective R := by
    intro b
    obtain ⟨p,⟨a,rfl⟩,ha⟩ := hf (fun y => if h : y ∈ s then b ⟨y,h⟩ else 0)
    exact ⟨a,funext (fun i => by simpa [R] using ha i.val i.property)⟩
  have hi : Function.Injective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi,Module.finrank_pi,← hc,Fintype.card_coe s]) (f:=R)).mpr hs
  let e := LinearEquiv.ofBijective R ⟨hi,hs⟩
  let A : (↥s → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) := (eval V d).comp e.symm.toLinearMap
  refine ⟨fun i => A (Pi.single i 1) x,?_⟩
  rintro _ ⟨a,rfl⟩
  have he : (∑ i : ↥s, eval V d a i.val • (Pi.single i 1 : ↥s → ℝ)) = e a := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rfl
  have hw := congrArg (fun b => A b x) he
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at hw
  have ha : A (e a) = eval V d a := by simp [A]
  rw [ha] at hw
  rw [← hw]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem large_weight {s : Finset (V → Bool)} {z : V → Bool} (hz : z ∈ s)
    {q : (V → Bool) → ℝ} (hq : q ∈ Poly V d) (h1 : q z = 1)
    (h0 : ∀ y ∈ s, y ≠ z → q y = 0) {x : V → Bool} {w : ↥s → ℝ}
    (hw : ∀ p ∈ Poly V d, p x = ∑ i : ↥s, w i * p i.val) :
    q x = w ⟨z,hz⟩ := by
  rw [hw q hq,Fintype.sum_eq_single ⟨z,hz⟩]
  · simp [h1]
  · intro i hi
    rw [h0 i.val i.property (fun he => hi (Subtype.ext he)),mul_zero]

theorem Amplifies.hard {L : ℝ} (H : Amplifies (Poly V d) (Fintype.card (Idx V d)) L)
    (k : Kind) : Hard V d k L := by
  classical
  obtain ⟨s,z,x,q,hc,hf,hz,hq,h1,h0,hL⟩ := H
  obtain ⟨w,hw⟩ := formula hc hf x
  rw [large_weight hz hq h1 h0 hw] at hL
  cases k with
  | exact =>
    refine ⟨fun y => q y = 0,q,hq,fun _ => Iff.rfl,?_⟩
    intro c h
    have hn : iev c z ≠ 0 := fun he => one_ne_zero (h1.symm.trans ((h z).mpr he))
    refine ⟨x,?_⟩
    rw [hw _ (iev_mem c),Fintype.sum_eq_single ⟨z,hz⟩, abs_mul]
    · exact hL.trans (le_mul_of_one_le_right (abs_nonneg _) (iev_gap c z hn))
    · intro i hi
      rw [(h i.val).mp (h0 i.val i.property (fun he => hi (Subtype.ext he))),mul_zero]
  | sign =>
    let y := fun v => if hv : v ∈ s then (if w ⟨v,hv⟩ < 0 then (-1:ℝ) else 1) else 0
    obtain ⟨p,hp,hpy⟩ := hf y
    obtain ⟨a,ha,hna⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).exists_notMem_finset
      (univ.image (fun v => -p v))
    let r := p + a • mon (∅ : Finset V)
    have hr : r ∈ Poly V d :=
      (Poly V d).add_mem hp ((Poly V d).smul_mem a (mon_mem (by simp)))
    have he (v : V → Bool) : r v = p v + a := by simp [r,mon]
    refine ⟨fun v => 0 < r v,r,hr,?_,?_⟩
    · intro v
      refine ⟨id, fun h => (le_of_not_gt h).lt_of_ne ?_⟩
      rw [he v]
      exact fun hh => hna (mem_image.mpr ⟨v,mem_univ _,by linarith⟩)
    intro c h
    have hl (i : ↥s) : |w i| ≤ w i * iev c i.val := by
      have hy : r i.val = (if w i < 0 then -1 else 1) + a := by
        rw [he,hpy i.val i.property];simp [y]
      obtain ⟨hv1,hv2⟩ := h i.val
      by_cases hi : w i < 0
      · rw [ite_eq_left hi] at hy
        have hv := hv2 (by linarith [ha.2])
        have hb := iev_gap c i.val hv.ne
        rw [abs_of_neg hv] at hb
        rw [abs_of_neg hi]
        nlinarith
      · rw [ite_eq_right hi] at hy
        have hv := hv1 (by linarith [ha.1])
        have hb := iev_gap c i.val hv.ne'
        rw [abs_of_pos hv] at hb
        exact (abs_of_nonneg (le_of_not_gt hi)).le.trans
          (le_mul_of_one_le_right (le_of_not_gt hi) hb)
    refine ⟨x,?_⟩
    rw [hw _ (iev_mem c)]
    exact hL.trans ((single_le_sum (f:=fun i => |w i|) (fun _ _ => abs_nonneg _)
      (mem_univ _)).trans ((sum_le_sum (fun i _ => hl i)).trans (le_abs_self _)))

end Weight
