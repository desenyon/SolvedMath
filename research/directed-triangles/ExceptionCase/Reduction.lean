import ExceptionCase.Restrict
/-! All tight vertices point to the same deleted vertex. Adding it back
leaves a nonempty set closed under successors in the original graph. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {H : Finset V}
  {a b u v : V}

theorem Gate.separated (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hu : Gate r d H u a) (hv : Gate r d H v b) (hab : a ≠ b) :
    v ∈ neutral r u := by
  have hb := hu.2.2.2 b hv.1 hab.symm
  have ha := hv.2.2.2 a hu.1 hab
  exact mem_neutral.mpr ⟨fun he => hr.asymmetric hb (he ▸ hv.2.1),
    fun h => ht ⟨u,v,b,h,hv.2.1,hb⟩, fun h => ht ⟨v,u,a,h,hu.2.1,ha⟩⟩

theorem Region.same (h : Region r d H) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) {s : H} (hs : Tight (inside r H) s)
    (ha : Gate r d H s a) :
    ∀ t : H, Tight (inside r H) t → Gate r d H t a := by
  classical
  let : Nonempty H := ⟨s⟩
  intro t hti
  by_contra hta
  let A := univ.filter (fun v : H => Tight (inside r H) v ∧ Gate r d H v a)
  let B := univ.filter (fun v : H => Tight (inside r H) v ∧ ¬ Gate r d H v a)
  have hA : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,hs,ha⟩⟩
  have hB : B.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,hti,hta⟩⟩
  apply tight_connected (inside_oriented hr H) (inside_free ht H)
    (fun u => (h.row hr hn u).2.2.1) hA hB
  · intro v hv
    by_cases he : Gate r d H v a <;> simp [A,B,hv,he]
  intro u hu v hv
  obtain ⟨_,hua⟩ := (mem_filter.mp hu).2
  obtain ⟨hvt,hva⟩ := (mem_filter.mp hv).2
  obtain ⟨_,b,hb⟩ := (h.row hr hn v).2.2.2 hvt
  have hab : a ≠ b := by rintro rfl; exact hva hb
  obtain ⟨he,h₁,h₂⟩ := mem_neutral.mp (Gate.separated hr ht hua hb hab)
  exact mem_neutral.mpr ⟨fun e => he (congrArg Subtype.val e),h₁,h₂⟩

theorem Region.single (h : Region r d H) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hp : 2 ≤ d) (hn : Fintype.card V ≤ 3*d) :
    Fintype.card V = 3*d ∧ ∃ a, a ∉ H ∧
      ∀ y ∈ H, ∃ u ∈ H, Gate r d H u a ∧ r u y := by
  obtain ⟨y,hy⟩ := h.nonempty
  let : Nonempty H := ⟨⟨y,hy⟩⟩
  have hh := h.row hr hn
  have hcov := core_cover (inside_oriented hr H) (inside_free ht H) hp
    (fun u => (hh u).1) (fun u => (hh u).2.1) (fun u => (hh u).2.2.1)
  obtain ⟨s,hs,_⟩ := hcov ⟨y,hy⟩
  obtain ⟨he,a,ha⟩ := (hh s).2.2.2 hs
  refine ⟨he,a,ha.1,?_⟩
  intro z hz
  obtain ⟨u,hu,huz⟩ := hcov ⟨z,hz⟩
  exact ⟨u,u.property,h.same hr ht hn hs ha u hu,huz⟩

theorem Region.reduce [DecidableEq V] (h : Region r d H) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (hp : 2 ≤ d) (hn : Fintype.card V ≤ 3*d) :
    Fintype.card V = 3*d ∧ ∃ a, a ∉ H ∧ ClosedOut r (insert a H) ∧
      ∀ y ∈ H, ∃ u ∈ H, Gate r d H u a ∧ r u y := by
  obtain ⟨he,a,ha,hcov⟩ := h.single hr ht hp hn
  refine ⟨he,a,ha,?_,hcov⟩
  intro v b hv hvb
  by_contra hb
  have hba : b ≠ a := fun e => hb (mem_insert.mpr (.inl e))
  have hbh : b ∉ H := fun hy => hb (mem_insert.mpr (.inr hy))
  rcases mem_insert.mp hv with rfl | hv
  · obtain ⟨y,hy⟩ := h.nonempty
    obtain ⟨u,_,hg,_⟩ := hcov y hy
    exact ht ⟨v,b,u,hvb,hg.2.2.2 b hbh hba,hg.2.1⟩
  obtain ⟨u,_,hg,huv⟩ := hcov v hv
  exact ht ⟨v,b,u,hvb,hg.2.2.2 b hbh hba,huv⟩

end
end Triangle
