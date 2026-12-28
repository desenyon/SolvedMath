module
public import N.Cover
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical
section
variable {K A B : Type} [Field K] [Fintype A] [AddCommGroup B] [Module K B]
  {v : A → B} {S T : Set A}

theorem dim_span (h : LinearIndepOn K v S) :
    finrank K (span K (v '' S)) = S.ncard := by
  have a := finrank_span_eq_card h.linearIndependent
  have z : Set.range (fun x : S => v x.val) = v '' S := by ext x; simp
  rw [← z,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact a

theorem aug [Module.Finite K B] (h : LinearIndepOn K v S) (g : LinearIndepOn K v T)
    (l : S.ncard < T.ncard) : ∃ x ∈ T, x ∉ S ∧ LinearIndepOn K v (insert x S) := by
  by_cases u : ∀ x ∈ T, v x ∈ span K (v '' S)
  · have e : span K (v '' T) ≤ span K (v '' S) := by
      apply span_le.mpr
      rintro _ ⟨x,a,rfl⟩
      exact u x a
    rw [← dim_span h,← dim_span g] at l
    exact (not_lt_of_ge (Submodule.finrank_mono e) l).elim
  push Not at u
  obtain ⟨x,hx,z⟩ := u
  have b : x ∉ S := fun a => z (subset_span (mem_image_of_mem _ a))
  exact ⟨x,hx,b,(linearIndepOn_insert b).mpr ⟨h,z⟩⟩

def represented (K : Type) [Field K] {A B : Type} [Fintype A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] (w : A → B) : Matroid A :=
  (IndepMatroid.ofFinite (Set.toFinite univ) (LinearIndepOn K w)
    (linearIndepOn_empty _ _) (fun _ _ h u => h.mono u) (fun _ _ => aug)
    (fun _ _ => subset_univ _)).matroid

variable [Module.Finite K B]

theorem linear_iff : (represented K v).Indep S ↔ LinearIndepOn K v S := by
  unfold represented
  exact IndepMatroid.matroid_indep_iff

omit [Module.Finite K B] in
theorem vanish (f : A → K) (h : ∀ x, x ∉ S → f x = 0) (v : A → B) :
    ∑ x : S, f x • v x = ∑ x, f x • v x := by
  have u := Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun x => f x • v x)
  have vv : ∑ x : (Sᶜ : Set A), f x • v x = (0 : B) :=
    Finset.sum_eq_zero fun x _ => by rw [h x x.property,zero_smul]
  exact (add_zero _).symm.trans ((congrArg (_ + ·) vv.symm).trans u)

omit [Module.Finite K B] in
theorem criterion : LinearIndepOn K v S ↔ ∀ f : A → K, (∀ x, x ∉ S → f x = 0) →
    (∑ x, f x • v x) = 0 → ∀ x, f x = 0 := by
  rw [LinearIndepOn,Fintype.linearIndependent_iff]
  constructor
  · intro h f a r x
    by_cases u : x ∈ S
    · exact h (fun y => f y) ((vanish f a v).trans r) ⟨x,u⟩
    exact a x u
  intro h g hg x
  let f : A → K := fun y => if hy : y ∈ S then g ⟨y,hy⟩ else 0
  have z : ∀ y, y ∉ S → f y = 0 := fun y hy => dite_eq_right hy
  have vv : ∑ y, f y • v y = 0 := by
    rw [← vanish f z v]
    simpa [f] using hg
  simpa [f] using h f z vv x

end

variable {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K))
def point (x : E) := U.mkQ (Pi.single x 1)

theorem combine (f : E → K) : ∑ x, f x • point U x = U.mkQ f := by
  unfold point
  simp only [←map_smul,←map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem free (S : Set E) : LinearIndepOn K (point U) S ↔
    ∀ f ∈ U, (∀ x, x ∉ S → f x = 0) → ∀ x, f x = 0 := by
  rw [criterion]
  simp only [combine,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h f a b => h f b a,fun h f a b => h f b a⟩

theorem span_all : span K (range (point U)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f,rfl⟩ := U.mkQ_surjective x
  rw [←combine]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i)))

theorem large_set (small : 2 * finrank K U ≤ Fintype.card E) :
    ∃ B : Set E, LinearIndepOn K (point U) B ∧ Fintype.card E ≤ 2 * B.ncard := by
  obtain ⟨ι,a,i,s,u⟩ := exists_linearIndependent' K (point U)
  let : Fintype ι := Fintype.ofInjective a i
  refine ⟨range a,(linearIndepOn_range_iff i _).mpr u,?_⟩
  have t := finrank_span_eq_card u
  rw [s,span_all,finrank_top] at t
  rw [ncard_range_of_injective i,Nat.card_eq_fintype_card,←t]
  have g := U.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card] at g
  omega
