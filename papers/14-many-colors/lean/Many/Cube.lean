import Many.Growth
import Mathlib.Data.Sym.Card

/- Adapted from the graph library of SolvedMath, commit f21b989. See SOURCES.md. -/
/-! Cartesian product with one edge. Edges of the matching are labeled
by vertices of the old graph. -/
noncomputable section
namespace Cube
open Stars Finset
variable {V E C : Type} (G : Host V E)
def double : Host (V ⊕ V) (V ⊕ (E ⊕ E)) where
  a := Sum.elim Sum.inl (G.join G).a
  b := Sum.elim Sum.inr (G.join G).b
  loopless e := by
    cases e with
    | inl i => simp
    | inr e => exact (G.join G).loopless e
  simple e f h := by
    have l := fun i : V => Set.ext_iff.mp h (Sum.inl i)
    have r := fun i : V => Set.ext_iff.mp h (Sum.inr i)
    cases e with
    | inl i =>
      cases f with
      | inl j => simpa using l i
      | inr f =>
        cases f
        · simpa [Host.join] using r i
        · simpa [Host.join] using l i
    | inr e =>
      cases f with
      | inl j =>
        cases e
        · simpa [Host.join] using r j
        · simpa [Host.join] using l j
      | inr f => exact congrArg Sum.inr ((G.join G).simple e f h)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq C]
def bump (c : C) (a : C → ℕ) : C → ℕ := fun b => (if c=b then 1 else 0) + a b
def counts (x : E → C) (i : V) (c : C) :=
  ∑ e : E, if (i = G.a e ∨ i = G.b e) ∧ x e = c then 1 else (0:ℕ)

omit [DecidableEq E] [Fintype V] in
lemma counts_card (x : E → C) (i : V) (c : C) :
    counts G x i c = ((G.inc univ i).filter fun e => x e = c).card := by
  simp [counts,Host.inc,filter_filter]

omit [DecidableEq E] in
lemma left (x : V ⊕ (E ⊕ E) → C) (i : V) :
    counts (double G) x (.inl i) =
    bump (x (.inl i)) (counts G (fun e => x (.inr (.inl e))) i) := by
  funext c
  simp only [counts,Fintype.sum_sum_type,double,Host.join,Sum.elim_inl,Sum.elim_inr,
    Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inl_ne_inr,or_false,false_and,
    ite_false,sum_const_zero,add_zero,bump]
  simp_rw [ite_and,Fintype.sum_ite_eq]

omit [DecidableEq E] in
lemma right (x : V ⊕ (E ⊕ E) → C) (i : V) :
    counts (double G) x (.inr i) =
    bump (x (.inl i)) (counts G (fun e => x (.inr (.inr e))) i) := by
  funext c
  simp only [counts,Fintype.sum_sum_type,double,Host.join,Sum.elim_inl,Sum.elim_inr,
    Sum.map_inl,Sum.map_inr,Sum.inr.injEq,Sum.inr_ne_inl,or_false,false_or,false_and,
    ite_false,sum_const_zero,zero_add,bump]
  simp_rw [ite_and,Fintype.sum_ite_eq]
end Cube
/-! Condition on all colors in the joining matching. Given the matching
colors the two layers give identical weighted sums. -/
noncomputable section
namespace Cube
open Stars Finset
variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] (G : Host V E) (f : (C → ℕ) → ℝ)

def Z := ∑ x : E → C, ∏ i : V, f (counts G x i)
def layer (y : V → C) := ∑ x : E → C, ∏ i, f (bump (y i) (counts G x i))
def marginal (a : C → ℕ) := ∑ c, f (bump c a)

lemma reflected : Z (double G) f = ∑ y, layer G f y ^ 2 := by
  let e := Equiv.sumArrowEquivProdArrow V (E ⊕ E) C
  let t := Equiv.sumArrowEquivProdArrow E E C
  let F (y : V → C) (x : E → C) := ∏ i, f (bump (y i) (counts G x i))
  have b (y : V → C) :
      (∑ z : E ⊕ E → C, F y (t z).1 * F y (t z).2) = layer G f y ^ 2 := by
    rw [t.sum_comp (fun a => F y a.1 * F y a.2),Fintype.sum_prod_type,sq,layer,sum_mul]
    simp only [mul_sum,F]
  simp_rw [← b]
  rw [← Fintype.sum_prod_type (fun a : (V → C) × (E ⊕ E → C) =>
    F a.1 (t a.2).1 * F a.1 (t a.2).2)]
  apply Fintype.sum_equiv e
  intro x
  rw [Fintype.prod_sum_type]
  simp_rw [left,right];rfl

lemma collapse : (∑ y, layer G f y) = Z G (marginal f) := by
  unfold layer Z marginal
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  exact (Fintype.prod_sum (fun i c => f (bump c (counts G x i)))).symm

theorem doubling : Z G (marginal f) ^ 2 ≤ (Fintype.card C:ℝ) ^ Fintype.card V * Z (double G) f := by
  have b := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (layer G f)
  simpa only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
    Nat.cast_pow,collapse,reflected] using b

def hist {d : ℕ} (x : Fin d → C) (c : C) := ∑ j, if x j = c then 1 else (0:ℕ)
def total (d : ℕ) := ∑ x : Fin d → C, f (hist x)

lemma integrate (d : ℕ) : total f (d+1) = total (marginal f) d := by
  let e := Fin.consEquiv (n:=d) (fun _ => C)
  have b (c : C) (x : Fin d → C) : hist (e (c,x)) = bump c (hist x) := by
    funext a;unfold hist bump
    rw [Fin.sum_univ_succ];simp [e,Fin.consEquiv]
  rw [total,← e.sum_comp (fun x => f (hist x)),Fintype.sum_prod_type,sum_comm]
  simp only [b,total,marginal]
end Cube
/-! A finite simple witness for the common lower bound. -/
noncomputable section
namespace Cube
open Stars Finset Real
variable (C : Type) [Fintype C] [DecidableEq C]

theorem witness (d : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Host V E), Fintype.card V = 2^d ∧ 2*Fintype.card E = d*Fintype.card V ∧
      ∀ f : (C → ℕ) → ℝ, (∀ a, 0 ≤ f a) →
        total f d ^ Fintype.card V ≤ (Fintype.card C:ℝ)^Fintype.card E * Z G f := by
  induction d with
  | zero =>
    let G : Host Unit Empty := ⟨Empty.elim,Empty.elim,fun e => e.elim,fun e => e.elim⟩
    refine ⟨Unit,Empty,inferInstance,inferInstance,inferInstance,inferInstance,G,by simp,by simp,?_⟩
    intro f _
    have z (x : Fin 0 → C) : hist x = 0 := by funext i;simp [hist]
    have b (x : Empty → C) (i : Unit) : counts G x i = 0 := by funext j;simp [counts]
    simp [total,Z,z,b]
  | succ d ih =>
    obtain ⟨V,E,hV,v,hE,e,G,u,a,b⟩ := ih
    refine ⟨V ⊕ V,V ⊕ E ⊕ E,inferInstance,inferInstance,inferInstance,inferInstance,
      double G,?_,?_,?_⟩
    · rw [Fintype.card_sum,u,pow_succ];ring
    · simp only [Fintype.card_sum];nlinarith
    intro f hf
    have m (x) : 0 ≤ marginal f x := sum_nonneg fun c _ => hf _
    have t : 0 ≤ total (marginal f) d := sum_nonneg fun x _ => m _
    have w := pow_le_pow_left₀ (pow_nonneg t _) (b _ m) 2
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,integrate,pow_add,← sq]
    refine w.trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (doubling G f) (by positivity :
      0 ≤ ((Fintype.card C:ℝ)^Fintype.card E)^2)).trans_eq ?_
    rw [pow_add,pow_add];ring

def W (k d : ℕ) := (univ.filter (fun x : Fin d → C => ∀ c, hist x c ≤ k)).card
def allowed (k : ℕ) (a : C → ℕ) : ℝ := if ∀ c, a c ≤ k then 1 else 0
lemma total_allowed (k d : ℕ) : total (allowed C k) d = W C k d := by
  simp [total,allowed,W]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
lemma Z_allowed (G : Host V E) (k : ℕ) :
    Z G (allowed C k) = (Palette.count C k G:ℝ) := by
  have h (x : E → C) : (∀ i c, counts G x i c ≤ k) ↔ Palette.valid C k G x := by
    simp [Palette.valid,counts_card]
  simp only [Z,allowed,Fintype.prod_boole]
  simp [h,Palette.count]

theorem finite_lower (k d : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Host V E), Fintype.card V = 2^d ∧
      ((W C k d:ℝ)/(√(Fintype.card C:ℝ))^d)^Fintype.card V ≤ (Palette.count C k G:ℝ) := by
  obtain ⟨V,E,v,a,e,b,G,n,m,h⟩ := witness C d
  refine ⟨V,E,v,a,e,b,G,n,?_⟩
  have t := h (allowed C k) (fun _ => by unfold allowed;split <;> norm_num)
  rw [total_allowed,Z_allowed] at t
  rw [div_pow,← pow_mul,← m,pow_mul,sq_sqrt (by positivity)]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rw [mul_comm];exact t)

theorem common_lower [Nonempty C] (k d : ℕ) :
    (W C k d:ℝ)/(√(Fintype.card C:ℝ))^d ≤ Palette.B C k := by
  obtain ⟨V,E,v,a,e,b,G,n,m⟩ := finite_lower C k d
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [n];positivity)
  have p : (Fintype.card V:ℝ) ≠ 0 := by positivity
  have h := Real.rpow_le_rpow (by positivity) m (show 0 ≤ 1/(Fintype.card V:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel p,Real.rpow_one] at h
  exact h.trans (Palette.graph_le C k G)
end Cube
/-! Count words by their first letter and prescribed histogram. -/
noncomputable section
namespace Cube
open Finset Nat
variable {C : Type} [Fintype C] [DecidableEq C]

def words (a : C → ℕ) (d : ℕ) := univ.filter (fun x : Fin d → C => hist x = a)
def down (a : C → ℕ) (c j : C) := a j - if c=j then 1 else 0
def fac (a : C → ℕ) := ∏ c, (a c)!

lemma consume (a : C → ℕ) (c : C) (h : 0 < a c) :
    bump c (down a c) = a ∧ fac a = a c * fac (down a c) := by
  constructor
  · funext j;by_cases e : c=j
    · subst j;simp [bump,down];omega
    simp [bump,down,e]
  unfold fac
  rw [← mul_prod_erase _ _ (mem_univ c),← mul_prod_erase univ (fun j => (down a c j)!) (mem_univ c)]
  have e : (a c)! = a c * (down a c c)! := by
    simp only [down,ite_true]
    simpa [Nat.sub_add_cancel h] using factorial_succ (a c-1)
  rw [e,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by simp [down,Ne.symm (mem_erase.mp hj).1]

omit [Fintype C] in
lemma hist_cons {d : ℕ} (c : C) (x : Fin d → C) :
    hist ((Fin.consEquiv (n:=d) (fun _ => C)) (c,x)) = bump c (hist x) := by
  funext a;unfold hist bump;rw [Fin.sum_univ_succ];simp [Fin.consEquiv]

lemma factorial_words (d : ℕ) (a : C → ℕ) (ha : ∑ c, a c = d) :
    d ! ≤ (words a d).card * fac a := by
  induction d generalizing a with
  | zero =>
    have e : a = 0 := by
      funext c;exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=a)
        (by intros;omega) (mem_univ c)).trans ha.le)
    have h (x : Fin 0 → C) : hist x = 0 := by funext i;simp [hist]
    simp [words,e,h,fac]
  | succ d ih =>
    let t (c : C) := (univ : Finset (Fin d → C)).filter fun x => bump c (hist x) = a
    have u : (words a (d+1)).card = ∑ c, (t c).card := by
      let e := Fin.consEquiv (n:=d) (fun _ => C)
      simp only [words,t,card_filter]
      rw [← e.sum_comp (fun x => if hist x = a then 1 else (0:ℕ)),Fintype.sum_prod_type]
      simp only [e,hist_cons]
    rw [u,sum_mul,factorial_succ,← ha,sum_mul]
    apply sum_le_sum;intro c _
    by_cases p : 0 < a c
    · obtain ⟨l,r⟩ := consume a c p
      have g : ∑ j, down a c j = d := by
        rw [← l] at ha
        simp [bump,sum_add_distrib] at ha;omega
      have b : words (down a c) d ⊆ t c := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hx).2,l]⟩
      have f := Nat.mul_le_mul_left (a c) ((ih _ g).trans (Nat.mul_le_mul_right _ (card_le_card b)))
      rw [r];exact f.trans_eq (by ring)
    simp [Nat.eq_zero_of_not_pos p]
end Cube
