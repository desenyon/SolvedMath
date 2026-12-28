module
public import E.Join

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def deck (W : Arr F (n+2) (n+1)) (j : Fin (n+1)) := bil (cut j W)

theorem deck_perm (W : Arr F (n+2) (n+1)) (s : Perm (Fin (n+1))) (j : Fin (n+1)) :
    deck (fun k => W (s k)) j = deck W (s j) := by
  obtain ⟨t,ht⟩ := cut_reorder s j
  let e := Perm.decomposeFin.symm (0,t)
  let f := Perm.decomposeFin.symm (0,e)
  have ez : e 0=0 := by simp [e,Perm.decomposeFin_symm_apply_zero]
  have es (k) : e k.succ = (t k).succ := by simp [e,Perm.decomposeFin_symm_apply_succ]
  have fz : f 0=0 := by simp [f,Perm.decomposeFin_symm_apply_zero]
  have fs (k) : f k.succ = (e k).succ := by simp [f,Perm.decomposeFin_symm_apply_succ]
  funext u v
  unfold deck bil
  rw [← pm_cols (add u (add v (cut (s j) W))) f]
  congr 1
  funext k
  cases k using Fin.cases with
  | zero => simp [fz]
  | succ k =>
    simp only [add_succ,fs]
    cases k using Fin.cases <;> simp [ez,es,cut,ht]

theorem bad_perm (W : Arr F (n+2) (n+1)) (s : Perm (Fin (n+1))) :
    Bad (fun k => W (s k)) ↔ Bad W :=
  ⟨fun h => by simpa using h.cols s.symm,fun h => h.cols s⟩

variable [Fintype F]

def highRate (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  av (fun W : Arr F (n+2) (n+1) => ind (Bad W ∧ ¬Low (deck W 0)))
def heavyRate (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  av (fun W : Arr F (n+2) (n+1) => ind (Bad W ∧ Heavy (deck W 0) δ))
def missRate (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  av (fun W : Arr F (n+3) (n+2) => ind (Bad W ∧ ¬Detect (deck W 0) δ (W (Fin.succ 0))))
def irregular (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  av (fun A : Arr F (n+3) n => av (fun x =>
    kernel (slices A x)*ind (¬RegularSlice (slices A) x δ)))

theorem av_miss (δ : ℝ) (i j : Fin (n+2)) (ne : i ≠ j) :
    av (fun W : Arr F (n+3) (n+2) => ind (Bad W ∧ ¬Detect (deck W i) δ (W j))) =
      missRate F n δ := by
  obtain ⟨s,hs,ht⟩ := ex_perm_pair i j ne
  rw [missRate,av_perm s (Y:=V F (n+3)) (fun W => ind (Bad W ∧ ¬Detect (deck W 0) δ (W (Fin.succ 0))))]
  simp only [bad_perm,deck_perm,hs,ht]

omit [Field F] in
theorem av_deal (f : Arr F (n+3) (n+2) → ℝ) :
    av f = av (fun A : Arr F (n+3) n => av (fun x => av (fun y => f (add y (add x A))))) := by
  rw [av_cons,av_swap,av_cons,av_swap]

omit [Fintype F] in
theorem deal_bad (A : Arr F (n+3) n) (x y : V F (n+3)) :
    NullAt (slices A x) y ↔ Bad (add y (add x A)) := bil_ker _ _

theorem av_high (F : Type) [Field F] [Fintype F] (n : ℕ) :
    av (fun A : Arr F (n+3) n => av (fun x =>
      kernel (slices A x)*ind (¬Low (slices A x)))) = highRate F (n+1) := by
  rw [highRate,av_deal]
  simp only [deck,cut_zero,kernel,bil_ker,ind_and,av_rmul,slices]

theorem av_extra (F : Type) [Field F] [Fintype F] (n : ℕ) :
    av (fun A : Arr F (n+3) n => av (fun x => av (fun y =>
      ind (NullAt (slices A x) y ∧ ¬Low (slices A y))))) = highRate F (n+1) := by
  rw [highRate,av_deal]
  apply av_eq
  intro A
  rw [av_swap]
  have g (x y : V F (n+3)) : NullAt (slices A y) x ↔ Bad (add y (add x A)) := by
    rw [← deal_bad,NullAt,NullAt]
    exact forall_congr' fun v => by rw [(isCubic A).rot,(isCubic A).swap v,← (isCubic A).rot]
  simp only [g,deck,cut_zero]
  rfl

theorem av_mid (F : Type) [Field F] [Fintype F] (n : ℕ) :
    av (fun A : Arr F (n+3) n => av (fun x => ind (∀ v w, slices A x v w = 0))) =
      beta F (n+3) (n+1) := by
  rw [beta,av_cons,av_swap]
  simp only [slices,bil_bad]

theorem irregular_le (odd : (2:F) ≠ 0) {δ : ℝ} (s : 0<δ) (u : δ<1)
    (big : 2 * size F ^ 3 ≤ δ^2 * size (Fin (n+3))) :
    irregular F n δ ≤ (2 * size F ^ 3 / δ^2) * beta F (n+2) n +
      beta F (n+3) (n+1) + (1 + size F^6) * highRate F (n+1) := by
  apply (av_le fun A => av_le (regular_cost odd s u (isCubic (n:=n) A))).trans
  simp only [av_add,av_mul,av_const,av_mid,av_high,av_extra]
  linarith [few_narrow s big]

theorem miss_le (F : Type) [Field F] [Fintype F] (n : ℕ) {δ : ℝ} (s : 0<δ) :
    missRate F n δ ≤ irregular F n δ := by
  rw [missRate,av_deal]
  apply av_le
  intro A
  apply av_le
  intro x
  rw [kernel,← av_rmul]
  apply av_le
  intro y
  rw [deck,cut_zero,add_succ,add_zero,← ind_and,deal_bad]
  exact ind_mono fun ⟨b,g⟩ => ⟨b,fun p => g (RegularSlice.detect p s (isCubic A))⟩

theorem av_heavy (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :
    av (fun A : Arr F (n+3) n => av (fun x => av (fun y =>
      ind (NullAt (slices A x) y ∧ Heavy (slices A y) δ)))) = heavyRate F (n+1) δ := by
  rw [heavyRate,av_deal]
  apply av_eq
  intro A
  rw [av_swap]
  have g (x y : V F (n+3)) : NullAt (slices A y) x ↔ Bad (add y (add x A)) := by
    rw [← deal_bad,NullAt,NullAt]
    exact forall_congr' fun v => by rw [(isCubic A).rot,(isCubic A).swap v,← (isCubic A).rot]
  simp only [g,deck,cut_zero]
  rfl

theorem mass_split (F : Type) [Field F] [Fintype F] (n : ℕ) {δ : ℝ} (s : 0<δ) (u : δ<1/6) :
    beta F (n+3) (n+2) ≤ irregular F n δ + 4 * heavyRate F (n+1) δ := by
  rw [beta,av_deal,irregular,← av_heavy,← av_mul,← av_add]
  apply av_le
  intro A
  rw [← av_mul,← av_add]
  apply av_le
  intro x
  simp only [← deal_bad]
  by_cases h : RegularSlice (slices A) x δ
  · rw [no (not_not.mpr h),mul_zero,zero_add]
    exact h.many s u (isCubic A)
  rw [yes h,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (av_nonneg fun _ => ind_nonneg _))
