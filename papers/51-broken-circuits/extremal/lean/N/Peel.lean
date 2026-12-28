module
public import N.Line

@[expose] public section
noncomputable section
namespace Gap
open Finset Module Submodule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {p d h : ℕ}

def totals (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (Vec K d → K) →ₗ[K] (Vec K d × Vec K d → K) where
  toFun f z := ∑ t : K, f (z.1 + t • z.2)
  map_add' f g := by ext z; simp [sum_add_distrib]
  map_smul' c f := by ext z; simp [mul_sum]

theorem totals_span (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (v : 0 < p) (l : d+1 ≤ p) :
    LinearMap.range (totals K d) ≤ span K ((fun e => totals K d (mon e)) '' (bad d p h : Set (Powers d))) := by
  rintro _ ⟨f,rfl⟩
  obtain ⟨P,u,rfl⟩ := Submodule.mem_map.mp
    (show f ∈ (MvPolynomial.restrictDegree (Fin d) K (Fintype.card K - 1)).map
      (MvPolynomial.evalₗ K _) by rw [MvPolynomial.map_restrict_dom_evalₗ];trivial)
  suffices z : totals K d (MvPolynomial.evalₗ K _ (∑ e ∈ P.support, (MvPolynomial.monomial e) (P.coeff e))) ∈
      span K ((fun e => totals K d (mon e)) '' (bad d p h : Set (Powers d))) by
    rwa [← MvPolynomial.as_sum P] at z
  rw [map_sum,map_sum]
  apply Submodule.sum_mem
  intro e he
  have a : MvPolynomial.evalₗ K (Fin d) ((MvPolynomial.monomial e) (P.coeff e)) =
      P.coeff e • (mon (K:=K) (fun i => e i)) := by
    ext x
    rw [MvPolynomial.evalₗ_apply,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    rfl
  rw [a,map_smul]
  apply Submodule.smul_mem
  have k (i : Fin d) : e i < p^h := by
    have := (MvPolynomial.mem_restrictDegree _ _ _).mp u e he i
    have y := Fintype.one_lt_card (α:=K)
    omega
  rcases split v h (fun i => e i) k with w|w
  · exact subset_span ⟨_,w,rfl⟩
  have z : totals K d (mon (fun i => e i)) = 0 := by
    ext t
    exact blank_line r q _ w v l t.1 t.2
  rw [z]
  exact zero_mem _

theorem totals_rank (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (v : 0 < p) (l : d+1 ≤ p) :
    finrank K (LinearMap.range (totals K d)) ≤ (p^d-1)^h := by
  let f := fun e : Powers d => totals K d (mon e)
  let S := (bad d p h : Set (Powers d))
  have a := finrank_span_le_card (R:=K) (f '' S)
  rw [← Set.ncard_eq_toFinset_card'] at a
  exact (finrank_mono (totals_span r q v l)).trans (a.trans
    ((Set.ncard_image_le (s:=S) (f:=f)).trans ((Set.ncard_coe_finset _).le.trans (bad_count d p h v))))

def early (o : Vec K d → ℕ) := {x | ∃ v, ∀ t : K, t ≠ 0 → o x < o (x + t • v)}

def delta (x : Vec K d) (y : Vec K d) : K := if x=y then 1 else 0

def column (x : Vec K d) : LinearMap.range (totals K d) := ⟨_,delta x,rfl⟩

theorem first_bound (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (v : 0 < p)
    (l : d+1 ≤ p) (o : Vec K d → ℕ) : (early o).ncard ≤ (p^d-1)^h := by
  let H := early o
  let A : H → LinearMap.range (totals K d) := fun i => column i.val
  have u : LinearIndependent K A := by
    apply Fintype.linearIndependent_iff.mpr
    intro g e i
    by_contra h
    obtain ⟨j,r,m⟩ := Set.exists_max_image {z | g z ≠ 0} (fun z : H => o z.val)
      (Set.toFinite _) ⟨i,h⟩
    obtain ⟨a,b⟩ := j.property
    have t := congrArg (fun y : LinearMap.range (totals K d) => y.val (j.val,a)) e
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at t
    have test (k : H) (hk : g k ≠ 0) : (A k).val (j.val,a) = if k=j then 1 else 0 := by
      change (∑ t : K, delta k.val (j.val+t • a)) = _
      rw [sum_eq_single_of_mem 0 (mem_univ _)]
      · simp [delta,Subtype.val_inj]
      intro y _ hy
      have z : k.val ≠ j.val + y • a := fun w => (b y hy).not_ge (w ▸ m k hk)
      simp [delta,z]
    rw [sum_eq_single_of_mem j (mem_univ _),test j r,ite_eq_left rfl,mul_one] at t
    · exact r t
    intro k _ w
    by_cases c : g k = 0
    · rw [c,zero_mul]
    rw [test k c,ite_eq_right w,mul_zero]
  have z := u.fintype_card_le_finrank.trans (totals_rank r q v l)
  rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at z
