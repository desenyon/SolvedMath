import Many.Network
import Many.Host
import Mathlib.Data.Finset.Powerset

/-! Counting all subgraphs of a simple host with specified degrees. -/
noncomputable section
namespace Many
open Stars Finset Real

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (G : Host V E) (S : Finset E)

omit [Fintype V] [DecidableEq E] in
lemma loopless (i : V) : i ∉ G.nb S i := by
  intro h
  obtain ⟨e,he,r⟩ := mem_image.mp h
  rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [Host.other,(G.loopless e).symm,G.loopless e] at r

omit [Fintype V] [DecidableEq E] in
lemma neighborhood (i : V) : Set.InjOn (G.other i) (G.inc S i) := by
  intro e he j hj h
  apply G.simple
  rw [G.ends S i e he, G.ends S i j hj,h]

omit [Fintype V] [DecidableEq E] in
lemma nbCard (i : V) : (G.nb S i).card = (G.inc S i).card :=
  card_image_of_injOn (neighborhood G S i)

omit [Fintype V] in
lemma dropped (e : E) (he : e ∈ S) (b : V → ℕ) (hb : ∀ i, (G.inc S i).card = b i)
    (x y : V) (hxy : (x = G.a e ∧ y = G.b e) ∨ (x = G.b e ∧ y = G.a e)) (i : V) :
    (G.inc (S.erase e) i).card = subPair b x y i := by
  have v : G.inc (S.erase e) i = (G.inc S i).erase e := by ext j;simp [Host.inc,and_assoc]
  rw [v]
  have u : (G.inc S i).card = ((G.inc S i).erase e).card +
      (if i = G.a e ∨ i = G.b e then 1 else 0) := by
    split
    next h => exact (card_erase_add_one (mem_filter.mpr ⟨he,h⟩)).symm
    next h => simp [erase_eq_of_notMem (show e ∉ G.inc S i by simp [Host.inc,he,h])]
  rw [hb] at u
  have a := G.loopless e
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold subPair <;>
    split_ifs at * <;> first | omega | grind

theorem factors (b : V → ℕ) (F : Finset (Finset E))
    (inside : ∀ t ∈ F, t ⊆ S) (deg : ∀ t ∈ F, ∀ i, (G.inc t i).card = b i) :
    (F.card : ℝ) ≤ exp (cost (G.nb S) b) := by
  classical
  let N := G.nb S
  have symm : Sym N := G.neigh_symm S
  induction eqm : (∑ i, b i) using Nat.strong_induction_on generalizing F b with
  | h m ih =>
    by_cases hm : m = 0
    · have zero (i : V) : b i = 0 := by
        have z := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      have sub : F ⊆ {∅} := by
        intro t ht
        apply mem_singleton.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have h := card_pos.mpr (show (G.inc t (G.a e)).Nonempty from
          ⟨e,by simp [Host.inc,he]⟩)
        rw [deg t ht,zero] at h
        omega
      have small : F.card ≤ 1 := (card_le_card sub).trans_eq (card_singleton _)
      simpa [cost,zero] using (show (F.card:ℝ) ≤ 1 by exact_mod_cast small)
    have localBound (i : V) (e : E) (he : e ∈ G.inc S i) :
        ((F.filter fun t => e ∈ t).card:ℝ) ≤ exp (cost N b) *
          ((b i:ℝ)*b (G.other i e)*(A N b i*A N b (G.other i e))) := by
      let j := G.other i e
      let Y := F.filter fun t => e ∈ t
      by_cases hy : Y.Nonempty
      · obtain ⟨t,ht⟩ := hy
        obtain ⟨mem,et⟩ := mem_filter.mp ht
        have adj : j ∈ N i := mem_image.mpr ⟨e,he,rfl⟩
        have rel : (i = G.a e ∧ j = G.b e) ∨ (i = G.b e ∧ j = G.a e) := by
          rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [j,Host.other,(G.loopless e).symm]
        have bi : 0 < b i := by
          rw [← deg t mem]
          exact card_pos.mpr ⟨e,mem_filter.mpr ⟨et,(mem_filter.mp he).2⟩⟩
        have bj : 0 < b j := by
          rw [← deg t mem]
          exact card_pos.mpr ⟨e,mem_filter.mpr ⟨et,by tauto⟩⟩
        let c := subPair b i j
        have lt : (∑ v, c v) < m := by
          rw [← eqm]
          exact sum_lt_sum (fun v _ => by unfold c subPair;omega)
            ⟨i,mem_univ _,by unfold c subPair;rw [ite_eq_left rfl];omega⟩
        let R := Y.image fun u => u.erase e
        have rc : R.card = Y.card := by
          apply card_image_of_injOn
          intro u hu v hv eq
          exact (insert_erase (mem_filter.mp hu).2).symm.trans
            ((congrArg (insert e) eq).trans (insert_erase (mem_filter.mp hv).2))
        have rs : ∀ u ∈ R, u ⊆ S := by
          intro u hu
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
          exact (erase_subset _ _).trans (inside _ (mem_filter.mp hv).1)
        have rd : ∀ u ∈ R, ∀ v, (G.inc u v).card = c v := by
          intro u hu
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
          obtain ⟨memv,ev⟩ := mem_filter.mp hv
          exact dropped G v e ev b (deg v memv) i j rel
        have w := ih _ lt c R rs rd rfl
        rw [rc] at w
        exact w.trans (stepCost N b symm (loopless G S) adj bi bj)
      · rw [show (F.filter fun t => e ∈ t) = ∅ from not_nonempty_iff_eq_empty.mp hy,card_empty,
          Nat.cast_zero]
        unfold A price
        positivity
    have row (i : V) : (F.card:ℝ)*b i ≤ exp (cost N b) *
        (∑ j ∈ N i, (b i:ℝ)*b j*(A N b i*A N b j)) := by
      have l : (∑ e ∈ G.inc S i, ((F.filter fun t => e ∈ t).card:ℝ)) = (F.card:ℝ)*b i := by
        have a (t : Finset E) (ht : t ∈ F) : (G.inc S i).filter (· ∈ t) = G.inc t i := by
          ext e
          simp only [Host.inc,mem_filter]
          exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨inside t ht h.1,h.2⟩,h.1⟩⟩
        simp_rw [← sum_boole]
        rw [sum_comm]
        simp_rw [sum_boole]
        rw [sum_congr (s₂:=F) rfl (g:=fun _ => (b i:ℝ))
          (fun t ht => by rw [a t ht,deg t ht])]
        simp
      rw [← l,mul_sum]
      unfold N Host.nb
      rw [sum_image (neighborhood G S i)]
      exact sum_le_sum (localBound i)
    have v := sum_le_sum (s:=univ) (fun i _ => row i)
    rw [← mul_sum,← mul_sum] at v
    have pos : 0 < ∑ i, (b i:ℝ) := by
      exact_mod_cast (show 0 < ∑ i, b i by omega)
    exact le_of_mul_le_mul_right
      (v.trans (mul_le_mul_of_nonneg_left (budget N b symm) (exp_pos _).le)) pos
end Many
