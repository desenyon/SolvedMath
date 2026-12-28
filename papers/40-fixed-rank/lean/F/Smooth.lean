module
public import F.Average

@[expose] public section
noncomputable section
namespace Fixed
open Real Set MeasureTheory Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : K ι}

def smoothed (b x : ι → κ → ℝ) : K ι :=
  fun i j => mix (fun k => b i k+b j k) (fun k => x i k-x j k)

theorem Test.start (ha : Test a) (x : ι → κ → ℝ) : Good a (smoothed 0 x) := by
  let v : ι → Space κ := fun i => WithLp.toLp 2 (x i)
  have he (i j : ι) : ‖v i - v j‖ = √(∑ k, (x i k-x j k)^2) := by
    rw [← sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
    simp [v,Real.norm_eq_abs]
  have h := acts_dist (a := a) v 2 (by norm_num) _ ha.one
  unfold smoothed
  simp only [Pi.zero_apply,zero_add,mix_zero]
  simp only [one_mul,he,neg_mul] at h
  exact h

theorem Test.step [DecidableEq κ] (ha : Test a) {b : ι → κ → ℝ} (hb : ∀ i k, 0 ≤ b i k)
    (hh : ∀ x, Good a (smoothed b x)) (c : ι → ℝ)
    (hc : ∀ i j, i ≠ j → c i * c j = 0) (l : κ) (x : ι → κ → ℝ) :
    Good a (smoothed (fun i k => b i k + if k=l then (c i)^2 else 0) x) := by
  let y := fun (u : ℝ) i k => x i k + if k=l then c i*u else 0
  apply ha.average (fun u => smoothed b (y u)) (fun u => hh _)
  · intro i j hij
    have he (u : ℝ) (k : κ) :
        y u i k - y u j k = x i k - x j k + if k=l then (c i-c j)*u else 0 := by
      unfold y; split <;> ring
    have hg (k : κ) :
        b i k + (if k=l then (c i)^2 else 0) + (b j k + if k=l then (c j)^2 else 0) =
        b i k+b j k + if k=l then (c i-c j)^2 else 0 := by
      split <;> nlinarith only [hc i j hij]
    simp only [smoothed,he,hg]
    exact mix_blur (b := fun k => b i k+b j k) (fun k => add_nonneg (hb _ _) (hb _ _))
      (fun k => x i k - x j k) l (c i-c j)
  · intro i j _
    exact mix_pos (fun k => by have := hb i k; have hj := hb j k; dsimp only; split <;> positivity) _

theorem Test.all (ha : Test a) {b : ι → κ → ℝ} (hb : ∀ i k, 0 ≤ b i k) (x : ι → κ → ℝ) :
    Good a (smoothed b x) := by
  classical
  let B (s : Finset (ι × κ)) := fun i k => if (i,k) ∈ s then b i k else 0
  suffices hh : ∀ s x, Good a (smoothed (B s) x) by simpa [B] using hh univ x
  intro s
  induction s using Finset.induction_on with
  | empty => intro y; rw [show B ∅ = 0 by ext; simp [B]]; exact ha.start _
  | @insert q s hq ih =>
    intro y
    obtain ⟨u,l⟩ := q
    let c := fun i => if i=u then √(b u l) else 0
    have hc (i j : ι) (hij : i ≠ j) : c i * c j = 0 := by
      by_cases hi : i=u
      · subst i; simp [c,Ne.symm hij]
      · simp [c,hi]
    have he : B (insert (u,l) s) =
        fun i k => B s i k + if k=l then (c i)^2 else 0 := by
      funext i k
      by_cases hi : i=u <;> by_cases hk : k=l <;> simp [B,c,hi,hk,hq,sq_sqrt (hb _ _)]
    rw [he]
    exact ha.step (fun i k => by unfold B; split; exact hb _ _; exact le_rfl) ih c hc l y
