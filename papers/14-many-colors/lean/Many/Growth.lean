import Many.Host
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- Adapted from the graph library of SolvedMath, commit f21b989. See SOURCES.md. -/
/-! Extremal coloring counts and their growth for every finite palette. -/
noncomputable section
namespace Palette
open Finset Stars Filter Topology Real
variable {V E U J : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype J]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [DecidableEq J]
variable (C : Type) [Fintype C] [DecidableEq C] (k : ℕ) (G : Host V E) (H : Host U J)

def valid (x : E → C) := ∀ i ∈ (univ : Finset V), ∀ c ∈ (univ : Finset C),
  ((G.inc univ i).filter fun e => x e = c).card ≤ k
instance (x : E → C) : Decidable (valid C k G x) := by unfold valid;infer_instance
def count := (univ.filter (valid C k G)).card

omit [DecidableEq E] [DecidableEq J] in
lemma combined (x : E ⊕ J → C) :
    valid C k (G.join H) x ↔ valid C k G (x ∘ Sum.inl) ∧ valid C k H (x ∘ Sum.inr) := by
  have l (i : V) (c : C) : (((G.join H).inc univ (.inl i)).filter fun e => x e = c).card =
      ((G.inc univ i).filter fun e => x (.inl e) = c).card := by
    symm
    refine card_bij (fun e _ => Sum.inl e) (fun e h => ?_) (by simp) ?_
    · simp only [Host.inc,mem_filter] at h ⊢; simpa [Host.join] using h
    · rintro (e|e) h
      · exact ⟨e,by simp only [Host.inc,mem_filter] at h ⊢; simpa [Host.join] using h,rfl⟩
      · simp only [Host.inc,mem_filter] at h; simp [Host.join] at h
  have r (j : U) (c : C) : (((G.join H).inc univ (.inr j)).filter fun e => x e = c).card =
      ((H.inc univ j).filter fun e => x (.inr e) = c).card := by
    symm
    refine card_bij (fun e _ => Sum.inr e) (fun e h => ?_) (by simp) ?_
    · simp only [Host.inc,mem_filter] at h ⊢; simpa [Host.join] using h
    · rintro (e|e) h
      · simp only [Host.inc,mem_filter] at h; simp [Host.join] at h
      · exact ⟨e,by simp only [Host.inc,mem_filter] at h ⊢; simpa [Host.join] using h,rfl⟩
  simp only [valid,mem_univ,forall_true_left,Sum.forall,l,r,Function.comp_apply]

theorem multiply : count C k (G.join H) = count C k G * count C k H := by
  unfold count
  rw [← card_product]
  let e := Equiv.sumArrowEquivProdArrow E J C
  have m (x) : x ∈ univ.filter (valid C k (G.join H)) ↔
      e x ∈ (univ.filter (valid C k G)) ×ˢ (univ.filter (valid C k H)) := by
    simp [combined];rfl
  refine card_bij (fun x _ => e x) (fun x hx => (m x).mp hx) (fun _ _ _ _ h => e.injective h) ?_
  intro y hy
  exact ⟨e.symm y,(m _).mpr (by simpa using hy : e (e.symm y) ∈ _),e.apply_symm_apply y⟩

omit [DecidableEq E] in
lemma degree_cap (x : E → C) (hx : valid C k G x) (v : V) :
    (G.inc univ v).card ≤ k * Fintype.card C := by
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=x) (fun _ _ => mem_univ _)]
  simpa [Nat.mul_comm] using (sum_le_sum (s:=univ) (fun c h => hx v (mem_univ _) c h))

theorem cap [Nonempty C] :
    count C k G ^ 2 ≤ Fintype.card C ^ (Fintype.card V * (k * Fintype.card C)) := by
  by_cases h : count C k G = 0
  · simp [h]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h : 0 < count C k G)
  have b := sum_le_sum (s:=univ) (fun v _ => degree_cap C k G x (mem_filter.mp hx).2 v)
  rw [Four.hand,card_univ,sum_const,card_univ,smul_eq_mul,mul_comm 2] at b
  have z := card_le_univ (univ.filter (valid C k G))
  rw [Fintype.card_fun] at z
  refine (Nat.pow_le_pow_left z 2).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Fintype.card_pos) b

def attainable (n : ℕ) : Set ℕ :=
  {z | ∃ (W T : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype T)
    (_ : DecidableEq T) (A : Host W T), Fintype.card W = n ∧ count C k A = z}
def M (n : ℕ) := sSup (attainable C k n)

lemma isolated (n : ℕ) : 1 ∈ attainable C k n := by
  let A : Host (Fin n) Empty := ⟨Empty.elim,Empty.elim,fun e => e.elim,fun e => e.elim⟩
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,A,Fintype.card_fin _,?_⟩
  have a (x : Empty → C) : valid C k A x := by
    intro i _ c _;simp [Host.inc]
  simp [count,a]

variable [Nonempty C]

theorem attain_bound {n z} (h : z ∈ attainable C k n) :
    z^2 ≤ Fintype.card C ^ (n*(k*Fintype.card C)) := by
  obtain ⟨W,T,a,b,c,d,A,rfl,rfl⟩ := h
  exact cap C k A
lemma bounded (n : ℕ) : BddAbove (attainable C k n) :=
  ⟨Fintype.card C ^ (n*(k*Fintype.card C)), fun z hz =>
      (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans (attain_bound C k hz)⟩

theorem maximum (n : ℕ) : M C k n ∈ attainable C k n :=
  Nat.sSup_mem ⟨_,isolated C k n⟩ (bounded C k n)
theorem one_le (n : ℕ) : 1 ≤ M C k n := le_csSup (bounded C k n) (isolated C k n)

theorem combine (m n : ℕ) : M C k m * M C k n ≤ M C k (m+n) := by
  obtain ⟨W,T,a,b,c,d,A,ha,ea⟩ := maximum C k m
  obtain ⟨W',T',a',b',c',d',A',hb,eb⟩ := maximum C k n
  apply le_csSup (bounded C k _)
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,A.join A',
    by simp [ha,hb], by rw [multiply,ea,eb]⟩
end Palette
/-! The order limit exists and is exactly the supremum over nonzero orders. -/
noncomputable section
namespace Palette
open Filter Topology Real Stars
variable (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] (k : ℕ)
def rate (n : ℕ) := (M C k n : ℝ) ^ (1/(n:ℝ))
def B := sSup (rate C k '' Set.Ici 1)

lemma mpos (n) : 0 < (M C k n : ℝ) := by
  exact_mod_cast (one_le C k n : 0 < M C k n)
lemma sc (m n : ℕ) : log (M C k m : ℝ) + log (M C k n : ℝ) ≤ log (M C k (m+n) : ℝ) := by
  rw [← log_mul (mpos C k m).ne' (mpos C k n).ne']
  exact log_le_log (mul_pos (mpos C k m) (mpos C k n)) (by exact_mod_cast combine C k m n)

lemma sub : Subadditive (fun n => -log (M C k n : ℝ)) := by
  intro m n
  simpa only [neg_add_rev,add_comm] using neg_le_neg (sc C k m n)

lemma log_bound (n : ℕ) : 2*log (M C k n : ℝ) ≤
    (n:ℝ) * ((k:ℝ)*Fintype.card C) * log (Fintype.card C : ℝ) := by
  have z := attain_bound C k (maximum C k n)
  have r := log_le_log (pow_pos (mpos C k n) 2)
    (show (M C k n : ℝ)^2 ≤ (Fintype.card C : ℝ)^(n*(k*Fintype.card C)) by exact_mod_cast z)
  rw [log_pow,log_pow] at r
  push_cast at r
  exact r

lemma lb : BddBelow (Set.range fun n : ℕ => -log (M C k n : ℝ) / (n:ℝ)) := by
  refine ⟨-(((k:ℝ)*Fintype.card C) * log (Fintype.card C : ℝ))/2,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n=0
  · simp only [hn,Nat.cast_zero,div_zero]
    have p := log_nonneg (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card C) :
      1 ≤ (Fintype.card C : ℝ))
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  rw [le_div_iff₀ (show 0 < (n:ℝ) by positivity)]
  linarith [log_bound C k n]

lemma formula (n : ℕ) : rate C k n = exp (-(-log (M C k n : ℝ) / (n:ℝ))) := by
  rw [rate,rpow_def_of_pos (mpos C k n),neg_div,neg_neg,mul_one_div]

lemma sup_eq : B C k = exp (-(sub C k).lim) := by
  have t := (sub C k).tendsto_lim (lb C k)
  have r : Tendsto (rate C k) atTop (𝓝 (exp (-(sub C k).lim))) := by
    simp_rw [show rate C k = fun n => exp (-(-log (M C k n : ℝ) / (n:ℝ))) from
      funext (formula C k)]
    exact t.neg.rexp
  have u : ∀ x ∈ rate C k '' Set.Ici 1, x ≤ exp (-(sub C k).lim) := by
    rintro _ ⟨n,hn,rfl⟩
    rw [formula,Real.exp_le_exp,neg_le_neg_iff]
    exact (sub C k).lim_le_div (lb C k) (Nat.ne_of_gt hn)
  exact le_antisymm (csSup_le (Set.nonempty_Ici.image (rate C k)) u)
    (le_of_tendsto r ((eventually_ge_atTop 1).mono
      (fun n h => le_csSup (s:=rate C k '' Set.Ici 1) ⟨_,u⟩ ⟨n,h,rfl⟩)))

theorem limit : Tendsto (rate C k) atTop (𝓝 (B C k)) := by
  rw [sup_eq, show rate C k = fun n => exp (-(-log (M C k n : ℝ) / (n:ℝ))) from
    funext (formula C k)]
  exact ((sub C k).tendsto_lim (lb C k)).neg.rexp

theorem graph_le {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty V] (G : Host V E) :
    (count C k G : ℝ) ^ (1/(Fintype.card V:ℝ)) ≤ B C k := by
  have b : count C k G ≤ M C k (Fintype.card V) :=
    le_csSup (bounded C k _) ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,G,rfl,rfl⟩
  refine le_trans (b:=rate C k (Fintype.card V)) (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast b) (by positivity)) ?_
  rw [formula,sup_eq,Real.exp_le_exp,neg_le_neg_iff]
  exact (sub C k).lim_le_div (lb C k) Fintype.card_ne_zero
end Palette
