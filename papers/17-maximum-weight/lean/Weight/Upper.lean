module

public import Weight.Margin
public import Weight.Hadamard

@[expose] public section
noncomputable section
namespace Weight
open Finset Matrix
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

def sample (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) (s : Finset (V → Bool)) :
    (Idx V d → ℝ) →ₗ[ℝ] (↥s → ℝ) where
  toFun c i := eval V d c i.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem sample_onto {s : Finset (V → Bool)} (hs : Free (Poly V d) s) :
    Function.Surjective (sample V d s) := by
  intro b
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hs (fun y => if h : y ∈ s then b ⟨y,h⟩ else 0)
  exact ⟨a,funext (fun i => by simpa [sample] using ha i.val i.property)⟩

theorem eval_injective : Function.Injective (eval V d) := by
  have hi := sample_onto (free_points (show mons V d ⊆ mons V d from Subset.rfl))
  have hd : (mons V d).card = ((mons V d).image pt).card :=
    (card_image_of_injective _ pt_inj).symm
  have he : Function.Injective (sample V d ((mons V d).image pt)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,hd])
        (f:=sample V d _)).mpr hi
  intro a b h
  exact he (funext fun i => congrFun h i.val)

def detBound (n : ℕ) := Real.sqrt ((n:ℝ)^n)

theorem tight_matrix {p : (V → Bool) → ℝ} (hp : p ∈ Poly V d) :
    ∃ (a : Idx V d → ℝ) (A : Matrix (Idx V d) (Idx V d) ℝ),
      Margin p (eval V d a) ∧ Function.Injective A.mulVec ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, (A *ᵥ a) i = 0 ∨ (A *ᵥ a) i = 1 ∨ (A *ᵥ a) i = -1) := by
  obtain ⟨s,_,hf,⟨a,rfl⟩,hm,hb,ht⟩ := tight hp
  have hi : Function.Injective (sample V d s) := by
    intro b c h
    apply eval_injective
    apply sub_eq_zero.mp
    apply ht _ ((Poly V d).sub_mem ⟨b,rfl⟩ ⟨c,rfl⟩)
    intro x hx
    exact sub_eq_zero.mpr (congrFun h ⟨x,hx⟩)
  have hc : Fintype.card (Idx V d) = Fintype.card ↥s := by
    have he := (LinearEquiv.ofBijective _ ⟨hi,sample_onto hf⟩).finrank_eq
    rwa [Module.finrank_pi,Module.finrank_pi] at he
  let e := Fintype.equivOfCardEq hc
  let A : Matrix (Idx V d) (Idx V d) ℝ := Matrix.of fun i j => mon j.val (e i).val
  have he (b : Idx V d → ℝ) (i : Idx V d) : (A *ᵥ b) i = eval V d b (e i).val := by
    rw [mulVec,dotProduct,eval_apply]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  refine ⟨a,A,hm,?_,fun i j => mon_bit j.val (e i).val,?_⟩
  · intro b c h
    apply hi
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact (he b i).symm.trans ((congrFun h i).trans (he c i))
  · intro i
    rw [he]
    by_cases hz : eval V d a (e i).val = 0
    · exact .inl hz
    · exact .inr (eq_or_eq_neg_of_abs_eq (le_antisymm (hb _ (e i).property) (margin_abs hm _ hz)))

theorem integral_multiple {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (a : I → ℝ) (hi : Function.Injective A.mulVec)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hb : ∀ i, (A *ᵥ a) i = 0 ∨ (A *ᵥ a) i = 1 ∨ (A *ᵥ a) i = -1) :
    ∃ c : I → ℤ, (∀ i, |(c i:ℝ)| ≤ detBound (Fintype.card I)) ∧
      ∃ t : ℝ, 0 < t ∧ (fun i => (c i:ℝ)) = t • a := by
  have hn : A.det ≠ 0 :=
    (isUnit_iff_isUnit_det A |>.mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero
  have he : A.cramer (A *ᵥ a) = A.det • a := by
    apply hi
    rw [mulVec_cramer,mulVec_smul]
  have h (i : I) : ∃ z : ℤ, A.det * a i = z ∧ |(z:ℝ)| ≤ detBound (Fintype.card I) := by
    let T := A.updateCol i (A *ᵥ a)
    have ht (j l : I) : T j l = 0 ∨ T j l = 1 ∨ T j l = -1 := by
      rw [show T = A.updateCol i (A *ᵥ a) by rfl,updateCol_apply]
      split
      · exact hb j
      · exact (ha j l).imp_right Or.inl
    obtain ⟨z,hz⟩ := det_integral T (by
      intro j l
      rcases ht j l with hh|hh|hh
      · exact ⟨0,by simpa⟩
      · exact ⟨1,by simpa⟩
      · exact ⟨-1,by simpa⟩)
    refine ⟨z,?_,?_⟩
    · exact (congrFun he.symm i).trans ((cramer_apply ..).trans hz)
    · rw [← hz]
      exact hadamard T (by intro j l; rcases ht j l with hh|hh|hh <;> norm_num [hh])
  choose c hc hbound using h
  rcases hn.lt_or_gt with hd|hd
  · refine ⟨fun i => -c i,fun i => by simpa using hbound i,-A.det,neg_pos.mpr hd,?_⟩
    ext i
    simp [← hc i]
  · exact ⟨c,hbound,A.det,hd,funext (fun i => (hc i).symm)⟩

instance : Nonempty (Idx V d) := ⟨⟨∅,by simp⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem reads_scale {p q : (V → Bool) → ℝ} (hm : Margin p q)
    {f : (V → Bool) → Prop} {k : Kind} (hp : Reads k f p) {t : ℝ} (ht : 0 < t) :
    Reads k f (t • q) := by
  cases k with
  | sign =>
    intro x
    simp only [Pi.smul_apply,smul_eq_mul]
    exact ⟨fun h => mul_pos ht (zero_lt_one.trans_le ((hm x).2.1 ((hp x).1 h))),
      fun h => mul_neg_of_pos_of_neg ht (((hm x).2.2 ((hp x).2 h)).trans_lt (by norm_num))⟩
  | exact =>
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,mul_eq_zero,ht.ne',false_or]
    rw [hp x]
    refine ⟨(hm x).1,fun h => ?_⟩
    rcases lt_trichotomy (p x) 0 with he|he|he
    · linarith [(hm x).2.2 he]
    · exact he
    · linarith [(hm x).2.1 he]

theorem upper {p : (V → Bool) → ℝ} (hp : p ∈ Poly V d)
    {f : (V → Bool) → Prop} {k : Kind} (hr : Reads k f p) :
    ∃ c : Idx V d → ℤ, Reads k f (iev c) ∧
      ∀ i, |(c i:ℝ)| ≤ detBound (Fintype.card (Idx V d)) := by
  obtain ⟨a,A,hm,hi,ha,hb⟩ := tight_matrix hp
  obtain ⟨c,hc,t,ht,he⟩ := integral_multiple A a hi ha hb
  refine ⟨c,?_,hc⟩
  rw [iev,he,map_smul]
  exact reads_scale hm hr ht

theorem eval_le {c : Idx V d → ℤ} {R : ℝ} (hc : ∀ i, |(c i:ℝ)| ≤ R)
    (x : V → Bool) : |iev c x| ≤ Fintype.card (Idx V d) * R := by
  rw [iev,eval_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Idx V d, R := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hc i)
      rcases mon_bit i.val x with he|he <;> simp [he]
    _ = _ := by simp

end Weight
