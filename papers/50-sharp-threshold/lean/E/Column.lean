module
public import E.Scalar

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F]
variable {n m k : ℕ}
omit [Fintype F] in
theorem lin_out (A : Arr F n m) (x : V F n) : lin (feat A) x = out A x := by
  funext r
  simp only [lin,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,feat,out,expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (r j) (mem_univ _)]
  · simp [basisAt]
  intro i _ h
  simp [basisAt,h]

def co (A : Arr F (m+1) m) (i : Fin (m+1)) := pm (add (basisAt i) A)

omit [Fintype F] in
theorem co_feat (A : Arr F (m+1) m) (i) (r : Row (m+1) (m+1)) : feat A i r = co A i :=
  pm_rows _ (Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective))

omit [Fintype F] in
theorem co_hits (A : Arr F (m+1) m) (p : Dist (Fin (m+1))) : coll p (co A) = coll p (feat A) := by
  have e (i j) : feat A i = feat A j ↔ co A i = co A j := by
    refine ⟨fun h => ?_,fun h => funext fun r => by rw [co_feat,co_feat,h]⟩
    exact congrFun h (Embedding.refl _)
  simp only [coll,e]

omit [Fintype F] in
theorem co_lin (A : Arr F (m+1) m) (x) : lin (co A) x = pm (add x A) := by
  have h := congrFun (lin_out A x) (Embedding.refl _)
  simp only [lin,Finset.sum_apply,Pi.smul_apply,co_feat] at h
  exact h

omit [Fintype F] in
theorem bad_feat {A : Arr F n m} (h : Bad A) (i : Fin n) :
    feat A i = 0 := (out_bad A _).mpr (h.cons _)

omit [Fintype F] in
theorem bad_coll {A : Arr F n m} (h : Bad A) (p : Dist (Fin n)) :
    coll p (feat A) = 1 := by simp [coll,bad_feat h]

variable {l e f u c : ℝ} {w : Fin n → ℝ} {b : Dist (Fin n)}

theorem square_cond {w : Fin (m+1) → ℝ} {b : Dist (Fin (m+1))}
    (a : Layer e l w b f u) (p : Fin (m+1) → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (z : F) (g : Arc F c) (pc : 0 < c)
    (d : 2*l ≤ 1) (A : Arr F (m+1) m) :
    |pr (joint p) (fun x => pm (add x A) = z) - 1/size F| ≤
      (1-f)*(1-c*l)*(coll (flat _) (feat A) - 1/size F) +
      f*(coll b (feat A) - 1/size F) + (1-f)*(1-(1-c*l))*ind (Bad A) + u := by
  by_cases ha : Bad A
  · rw [bad_coll ha,bad_coll ha,yes ha]
    have q : 2 ≤ size F := by unfold size; exact_mod_cast Fintype.one_lt_card (α:=F)
    have r : 1/size F ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) q
    have t : (1-f)*(c*l)*(1/size F) ≥ 0 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr a.cap) (mul_pos pc a.lp).le)
        (one_div_pos.mpr (size_pos F)).le
    apply abs_le.mpr
    constructor
    · linarith only [a.nonneg,t,r,pr_nonneg (joint p) (fun x => pm (add x A) = z)]
    linarith only [a.nonneg,t,pr_le (joint p) (fun x => pm (add x A) = z)]
  obtain ⟨i,t,r⟩ := active ha (Nat.lt_succ_self _)
  rw [co_feat] at r
  rw [no ha,mul_zero,_root_.add_zero]
  simpa only [co_hits,co_lin] using probe_scalar a p h (co A) z ⟨i,r⟩ g pc d

variable [NeZero n]

theorem short_cond (odd : (2:F) ≠ 0)
    (a : Layer e l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (g : Arc F c) (pc : 0 < c)
    (d : m+(k+1)=n) (r : 2*l*(k+1:ℝ) ≤ 1) (hk : 1 ≤ k)
    (A : Arr F n m) :
    pr (joint p) (fun x => Bad (add x A)) ≤
      (1-f)*(1-c*l*(k+1:ℝ))*coll (flat _) (feat A) + f*coll b (feat A) +
      (1-f)*(1-(1-c*l*(k+1:ℝ)))*ind (Bad A) + u := by
  by_cases ha : Bad A
  · rw [bad_coll ha,bad_coll ha,yes ha]
    linarith only [a.nonneg,pr_le (joint p) (fun x => Bad (add x A))]
  obtain ⟨s,t⟩ := small_rect odd ha d g a.ep a.eu a.lp pc r hk
  have y := probe_cost a p h (feat A) 0 s
  simp only [lin_out,out_bad] at y
  rw [no ha,mul_zero,_root_.add_zero,mul_assoc (1-f)]
  exact y.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t
    (sub_nonneg.mpr a.cap)) le_rfl) le_rfl)

def keep (l e : ℝ) (k : ℕ) := exp (-(l*(1-e)^2)*(k+1:ℝ))

theorem keep_le (p : 0 < l) (e : ℝ) (k : ℕ) : keep l e k ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by positivity))

theorem long_cond (a : Layer e l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (d : m+(k+1)=n) (A : Arr F n m) :
    pr (joint p) (fun x => Bad (add x A)) ≤
      (1-f)*keep l e k*(coll (flat _) (feat A)-1/n) + f*coll b (feat A) +
      (1-f)*(1-keep l e k)*ind (Bad A) + u +
      16/(n:ℝ)^4 * triples (extra A) + exp (-(e^2/8)*(k+1:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases ha : Bad A
  · have t : triples (extra A) = (n:ℝ)^3 := by
      have z (i j k : Fin n) : extra A i j k := ⟨i,by simp only [bad_feat ha]⟩
      simp [triples,z]; ring
    rw [bad_coll ha,bad_coll ha,yes ha,t]
    have x : 16/(n:ℝ)^4 * (n:ℝ)^3 = 16*(1/n) := by field_simp
    rw [x]
    have r := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (show 0 ≤ keep l e k from (exp_pos _).le) (sub_le_self 1 a.pos))
      (one_div_pos.mpr np).le
    have o := mul_le_mul_of_nonneg_right (keep_le a.lp e k) (one_div_pos.mpr np).le
    linarith only [pr_le (joint p) (fun x => Bad (add x A)),o,r,a.nonneg,
      (one_div_pos.mpr np),exp_pos (-(e^2/8)*(k+1:ℝ))]
  obtain ⟨s,t⟩ := large_rect ha d a.ep (by linarith [a.eu]) a.lp
  have y := probe_cost a p h (feat A) 0 s
  simp only [lin_out,out_bad] at y
  rw [no ha,mul_zero,_root_.add_zero]
  have z : 0 ≤ triples (extra A) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  unfold keep
  have fp := a.pos
  linarith only [y,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr a.cap),
    show 0 ≤ f*(16/(n:ℝ)^4 * triples (extra A) + exp (-(e^2/8)*(k+1:ℝ))) by positivity]
