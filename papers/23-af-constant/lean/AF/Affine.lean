module
public import AF.Extract

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Function Sum
variable {I : Type} [Fintype I] [DecidableEq I] {U : Sq I}
  {W : I → Sq I} {a : I → I → ℝ}

theorem det_rot (hu : Orth U) (M : Sq I) :
    (Uᴴ * M * U).det = M.det := by
  rw [det_mul,det_mul,mul_right_comm,← det_mul,show Uᴴ * U = 1 from hu,det_one,one_mul]

theorem det_plus (M : Sq I) (j : I) (t : ℂ) :
    (M+t • basic j).det = M.det + t * (M.updateCol j ((basic j).col j)).det := by
  have he : M+t • basic j = M.updateCol j ((fun i => M i j)+t • (basic j).col j) := by
    ext i k
    by_cases h : k = j
    · subst k; rw [updateCol_self]; rfl
    simp [h,Ne.symm h,basic]
  rw [he,det_updateCol_add,det_updateCol_smul,updateCol_eq_self]

theorem det_step (M : Sq I) (hu : Orth U) (j : I) (b : ℂ) :
    ∃ l : ℂ, ∀ t : ℂ, (M+t • b • proj (U.col j)).det = M.det + l*t := by
  refine ⟨b * ((Uᴴ * M * U).updateCol j ((basic j).col j)).det,fun t => ?_⟩
  rw [← det_rot hu,smul_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← proj_congr,← Matrix.mul_assoc Uᴴ (U * basic j),← Matrix.mul_assoc Uᴴ U,
    show Uᴴ * U = 1 from hu,one_mul,Matrix.mul_assoc (basic j),show Uᴴ * U = 1 from hu,
    mul_one,det_plus,det_rot hu]
  ring

theorem pencil_step (W : I → Sq I) (a : I → I → ℝ) (z : Key I → ℂ) (p : I × I) (t : ℂ) :
    pencilAt W a (update z (inl p) t) =
      pencilAt W a (update z (inl p) 0) + t • block W a p.1 p.2 := by
  have he (x : ℂ) : pencilAt W a (update z (inl p) x) =
      x • block W a p.1 p.2 + ∑ q ∈ univ.erase p, z (inl q) • block W a q.1 q.2 := by
    unfold pencilAt
    rw [← Fintype.sum_prod_type (fun q : I × I =>
      update z (inl p) x (inl q) • block W a q.1 q.2),
      ← add_sum_erase _ _ (mem_univ p),update_self]
    congr 1
    exact sum_congr rfl fun q hq => by simp [ne_of_mem_erase hq]
  rw [he,he,zero_smul,zero_add,add_comm]

theorem mate_step (z : Key I → ℂ) (p : I × I) (t : ℂ) :
    partner (update z (inr p) t) = partner (update z (inr p) 0) +
    (partner (update z (inr p) 1)-partner (update z (inr p) 0))*t := by
  simp only [partner_sum,← sum_sub_distrib,Finset.sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  let s := (mark g)ᶜ
  by_cases h : p ∈ s
  · have he (x : ℂ) : ∏ q ∈ s, update z (inr p) x (inr q) =
        x * ∏ q ∈ s.erase p, z (inr q) := by
      rw [← mul_prod_erase _ _ h,update_self]
      congr 1
      exact prod_congr rfl fun q hq => by simp [ne_of_mem_erase hq]
    rw [he,he,he]; ring
  have he (x : ℂ) : ∏ q ∈ s, update z (inr p) x (inr q) = ∏ q ∈ s, z (inr q) := by
    apply prod_congr rfl
    intro q hq
    have hn : q ≠ p := by rintro rfl; contradiction
    simp [hn]
  rw [he,he,he]; ring

theorem target_linear (hW : ∀ i, Orth (W i)) (a : I → I → ℝ) :
    linearVar (targetPoly W a) := by
  intro z p t
  unfold targetPoly
  cases p with
  | inl p =>
    have he (x : ℂ) : partner (update z (inl p) x) = partner z := by simp [partner]
    obtain ⟨l,hl⟩ := det_step (pencilAt W a (update z (inl p) 0)) (hW p.1) p.2 (a p.1 p.2)
    rw [he,he,he,pencil_step W a z p t,pencil_step W a z p 1]
    unfold block
    rw [hl,hl]; ring
  | inr p =>
    have he (x : ℂ) : pencilAt W a (update z (inr p) x) = pencilAt W a z := by simp [pencilAt]
    rw [he,he,he,mate_step z p t]; ring
