import Realize

/-! Minimize order first. On the chosen vertex type maximize the
arc set among all feasible triangle-free orientations. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {S : Finset V}

structure Example (r : V → V → Prop) : Prop where
  oriented : IsOriented r
  free : ¬HasTriangle r
  good : Feasible r

structure Least (r : V → V → Prop) : Prop extends Example r where
  small : ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop), Example s →
    Fintype.card V ≤ Fintype.card W

structure Packed (r : V → V → Prop) : Prop extends Least r where
  full : ∀ s : V → V → Prop, Example s → (∀ x y, r x y → s x y) → ∀ x y, s x y → r x y

open scoped Classical in
def edges (r : V → V → Prop) := (univ : Finset (V × V)).filter fun a => r a.1 a.2

@[simp] theorem mem_edges {x y : V} : (x,y) ∈ edges r ↔ r x y := by simp [edges]

theorem choose_packed (h : ¬WeightedCase) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop), Packed s := by
  classical
  let P := fun n => ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop),
    Fintype.card W = n ∧ Example s
  have hp : ∃ n, P n := by
    by_contra hn
    apply h
    intro W _ _ s hr hf
    by_contra ht
    exact hn ⟨_,W,inferInstance,inferInstance,s,rfl,hr,ht,hf⟩
  obtain ⟨W,fw,nw,s,eq,hs⟩ := Nat.find_spec hp
  let C := (univ : Finset (W → W → Prop)).filter Example
  obtain ⟨t,ht,hm⟩ := exists_max_image C (fun a => (edges a).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  refine ⟨W,fw,nw,t,⟨(mem_filter.mp ht).2,?_⟩,?_⟩
  · intro X _ _ g hg
    rw [eq]
    exact Nat.find_min' hp ⟨X,inferInstance,inferInstance,g,rfl,hg⟩
  intro g hg sub x y e
  have le := hm g (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have inc : edges t ⊆ edges g := by
    rintro ⟨a,b⟩ ha
    exact mem_edges.mpr (sub _ _ (mem_edges.mp ha))
  exact mem_edges.mp (show (x,y) ∈ edges t by
    rw [eq_of_subset_of_card_le inc le];exact mem_edges.mpr e)

omit [Fintype V] in
theorem coeff_inside (r : V → V → Prop) (S : Finset V) (x y : S) :
    coeff (inside r S) x y = coeff r x.val y.val := by
  by_cases e : x = y
  · subst y; simp only [coeff,ite_true]; rfl
  have ne : x.val ≠ y.val := fun t => e (Subtype.ext t)
  rw [off e,off ne]; rfl

theorem Least.proper (k : Least r) (hs : S.Nonempty) (hne : S ≠ univ)
    {w : V → ℤ} (hp : ∀ x ∈ S, 0 < w x) :
    ∃ x ∈ S, (∑ y ∈ S, coeff r x y * w y) ≤ 0 := by
  classical
  let : Nonempty S := hs.to_subtype
  by_contra! hn
  have hf : Feasible (inside r S) := by
    refine ⟨fun x => w x.val,fun x => hp _ x.property,?_⟩
    intro x
    have h := hn _ x.property
    rw [sum_subtype S (fun _ => Iff.rfl)] at h
    simpa only [evalRow,coeff_inside] using h
  have le := k.small S (inside r S) ⟨inside_oriented k.oriented S,inside_free k.free S,hf⟩
  rw [Fintype.card_coe] at le
  exact hne (eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ]))

theorem Least.reflects (k : Least r) : Reflects r := by
  classical
  obtain ⟨p,hp,hg⟩ := k.good
  intro w hw a
  by_contra! hn
  let S := univ.filter (fun i => w i < 0)
  obtain ⟨z,hz,hm⟩ := ArcDual.max_ratio S (fun i => -w i) p
    ⟨a,mem_filter.mpr ⟨mem_univ _,hn⟩⟩ (fun _ _ => hp _)
  have hz' : 0 < -w z := neg_pos.mpr (mem_filter.mp hz).2
  let f := fun i => -w z*p i + p z*w i
  have nn (i : V) : 0 ≤ f i := by
    by_cases hi : w i < 0
    · have h := hm i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      change p z * (-w i) ≤ p i * (-w z) at h
      rw [mul_neg,mul_comm (p i)] at h
      unfold f
      omega
    exact add_nonneg (mul_pos hz' (hp i)).le (mul_nonneg (hp z).le (le_of_not_gt hi))
  have pos (i : V) : 0 < evalRow r f i := by
    unfold f
    rw [combine]
    exact add_pos_of_pos_of_nonneg (mul_pos hz' (hg _)) (mul_nonneg (hp z).le (hw _))
  let U := univ.filter (fun i => 0 < f i)
  have nz : z ∉ U := by
    have ez : f z = 0 := by unfold f;ring
    simp [U,ez]
  have eq (i : V) : (∑ y ∈ U, coeff r i y * f y) = evalRow r f i := by
    exact sum_subset (subset_univ _) (fun j hj he => by
      have : f j = 0 := le_antisymm (le_of_not_gt (fun t => he (mem_filter.mpr ⟨hj,t⟩))) (nn j)
      rw [this,mul_zero])
  have ne : U.Nonempty := by
    by_contra hn'
    have h := eq z
    rw [not_nonempty_iff_eq_empty.mp hn',sum_empty] at h
    exact (pos z).ne h
  obtain ⟨x,_,hx⟩ := k.proper ne (fun e => nz (e.symm ▸ mem_univ z))
    (w := f) (fun _ hi => (mem_filter.mp hi).2)
  exact (pos x).not_ge ((eq x) ▸ hx)

end
end Triangle.Strict
