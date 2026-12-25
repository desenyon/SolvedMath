import Many.Factor
/-! Bound the cost of correlations in the missing colors by adding one edge at a time. -/
noncomputable section
namespace Many
open Finset Real Stars

variable {V E : Type} [Fintype V] [DecidableEq V] {k : ℕ}

abbrev Config (V : Type) (k : ℕ) := V → Fin (k+1)
def z (x : Config V k) (i : V) : ℝ := (x i).val
omit [Fintype V] [DecidableEq V] in
lemma zpos (x : Config V k) (i : V) : 0 ≤ z x i := Nat.cast_nonneg _
omit [Fintype V] [DecidableEq V] in
lemma zle (x : Config V k) (i : V) : z x i ≤ (k:ℝ) := by
  unfold z
  exact_mod_cast Nat.le_of_lt_succ (x i).isLt

variable (G : Host V E) (K l : ℝ) (u : V → ℝ)
def bond (x : Config V k) (e : E) := z x (G.a e) * z x (G.b e) / K
def energy (S : Finset E) (x : Config V k) :=
  (∑ i, z x i * (l + u i)) + ∑ e ∈ S, bond G K x e
def weight (S : Finset E) (x : Config V k) := exp (energy G K l u S x)
def Z (k : ℕ) (S : Finset E) := ∑ x : Config V k, weight G K l u S x
def R (k : ℕ) := ((k:ℝ)+1)*k*exp (2*k)

lemma clearSite (S : Finset E) (hK : 0 < K) (hl : l ≤ 0) (hu : ∀ i, u i ≤ 1)
    (cap : ∀ i, ((G.inc S i).card:ℝ)*k ≤ K)
    (x : Config V k) (i : V) (hx : x i ≠ 0) :
    weight G K l u S x ≤ exp (l+2*k) * weight G K l u S (Function.update x i 0) := by
  let y := Function.update x i 0
  have yi : z y i = 0 := by simp [z,y]
  have rest (j : V) (h : j ≠ i) : z y j = z x j := by simp [z,y,h]
  have a : 1 ≤ z x i := by
    have q : 1 ≤ (x i).val := Nat.one_le_iff_ne_zero.mpr (fun h => hx (Fin.ext h))
    unfold z
    exact_mod_cast q
  have t : ∑ j, z x j * (l + u j) ≤ (l+k) + ∑ j, z y j * (l + u j) := by
    rw [← sub_le_iff_le_add,← sum_sub_distrib,sum_eq_single i]
    · rw [yi,zero_mul,sub_zero,mul_add]
      exact add_le_add (by nlinarith) ((mul_le_of_le_one_right (zpos x i) (hu i)).trans (zle x i))
    · intro j _ h;rw [rest j h,sub_self]
    · simp
  have edge (e : E) :
      bond G K x e - bond G K y e ≤
        if i = G.a e ∨ i = G.b e then (k:ℝ)*k/K else 0 := by
    unfold bond
    split
    · apply le_trans (sub_le_self _ (div_nonneg (mul_nonneg (zpos _ _) (zpos _ _)) hK.le))
      exact div_le_div_of_nonneg_right (mul_le_mul (zle _ _) (zle _ _) (zpos _ _)
        (Nat.cast_nonneg _)) hK.le
    next h =>
      rw [rest _ (fun b => h (Or.inl b.symm)),rest _ (fun b => h (Or.inr b.symm)),sub_self]
  have s := sum_le_sum (s:=S) (fun e _ => edge e)
  rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at s
  have q : ((G.inc S i).card:ℝ) * ((k:ℝ)*k/K) ≤ k := by
    rw [← mul_div_assoc,div_le_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_right (cap i) (Nat.cast_nonneg (α:=ℝ) k)]
  unfold weight
  rw [← exp_add,exp_le_exp]
  change energy G K l u S x ≤ l+2*k+energy G K l u S y
  unfold energy
  unfold Host.inc at q
  linarith only [s,t,q]

lemma moment (S : Finset E) (hK : 0 < K) (hl : l ≤ 0) (hu : ∀ i, u i ≤ 1)
    (cap : ∀ i, ((G.inc S i).card:ℝ)*k ≤ K)
    (i : V) (v : Config V k → ℝ) (hv : ∀ x, 0 ≤ v x)
    (stable : ∀ x, v (Function.update x i 0) = v x) :
    (∑ x : Config V k, z x i * (v x * weight G K l u S x)) ≤
      R k * exp l * ∑ x, v x * weight G K l u S x := by
  classical
  let F (x : Config V k) := v x * weight G K l u S x
  let B := (k:ℝ) * exp (l+2*k)
  have bp : 0 ≤ B := by unfold B;positivity
  have fp (x : Config V k) : 0 ≤ F x := mul_nonneg (hv x) (exp_pos _).le
  have pick (a : Fin (k+1)) :
      ∑ x ∈ univ.filter (fun x : Config V k => x i = a), z x i * F x ≤ B * ∑ x, F x := by
    let Y := univ.filter (fun x : Config V k => x i = a)
    let reset (x : Config V k) := Function.update x i 0
    have inj : Set.InjOn reset Y := by
      intro x hx y hy h
      funext j
      by_cases b : j=i
      · subst j;exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      simpa [reset,b] using congrFun h j
    calc
      _ ≤ ∑ x ∈ Y, B * F (reset x) := by
        refine sum_le_sum fun x _ => ?_
        by_cases h : x i = 0
        · simpa [z,h] using mul_nonneg bp (fp (reset x))
        have q := clearSite G K l u S hK hl hu cap x i h
        have c := mul_le_mul (zle x i) (mul_le_mul_of_nonneg_left q (hv x))
          (fp x) (Nat.cast_nonneg _)
        unfold B F reset
        rw [stable]
        exact c.trans_eq (by ring)
      _ = B * ∑ x ∈ Y.image reset, F x := by rw [sum_image inj,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => fp x)) bp
  have c := sum_le_sum (s:=univ) (fun a _ => pick a)
  rw [sum_fiberwise _ (fun x : Config V k => x i),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at c
  refine c.trans_eq ?_
  change _ = R k * exp l * ∑ x, F x
  unfold R B
  rw [exp_add]
  push_cast
  ring
end Many
