import Frontier

/-! Normalize a hypothetical order-nine obstruction. A transitive
triple and the squares on its two short edges pin seven labels. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Nine
noncomputable section

structure Board where
  V : Type
  fin : Fintype V
  r : V → V → Prop
  pack : @Packed V fin r
  order : @Fintype.card V fin = 9
  x : ℕ → V
  all : ∀ v, v = x 0 ∨ v = x 1 ∨ v = x 2 ∨ v = x 3 ∨ v = x 4 ∨
    v = x 5 ∨ v = x 6 ∨ v = x 7 ∨ v = x 8
  ab : r (x 0) (x 1)
  ac : r (x 0) (x 2)
  bc : r (x 1) (x 2)
  bd : r (x 1) (x 3)
  de : r (x 3) (x 4)
  ea : r (x 4) (x 0)
  fb : r (x 5) (x 1)
  cg : r (x 2) (x 6)
  gf : r (x 6) (x 5)

instance (b : Board) : Fintype b.V := b.fin

theorem Board.inj (b : Board) {i j : ℕ} (hi : i < 9) (hj : j < 9)
    (h : b.x i = b.x j) : i = j := by
  let f : Fin 9 → b.V := fun t => b.x t.val
  have s : Function.Surjective f := by
    intro v
    rcases b.all v with h|h|h|h|h|h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
    · exact ⟨5,h.symm⟩
    · exact ⟨6,h.symm⟩
    · exact ⟨7,h.symm⟩
    · exact ⟨8,h.symm⟩
  have t := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨s,by simp [b.order]⟩
  exact congrArg Fin.val (t.1 (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) h)

variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

theorem anchor (k : Packed r) (hn : Fintype.card V = 9) : Nonempty Board := by
  classical
  have hr := k.oriented
  have ht := k.free
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac⟩ := k.finalClass.triple
  obtain ⟨d,_,e,_,bd,de,ea⟩ := k.paths.sq a ha b hb ab
  obtain ⟨g,_,f,_,cg,gf,fb⟩ := k.paths.sq b hb c hc bc
  have ad := mem_neutral.mp (Cycle.diagonal (show Cycle r a b d e from
    ⟨ab,bd,de,ea⟩) hr ht)
  have cf := mem_neutral.mp (Cycle.diagonal (show Cycle r c g f b from
    ⟨cg,gf,fb,bc⟩) hr ht)
  have ndf : ¬r d f := fun df => ht ⟨b,d,f,bd,df,fb⟩
  have fd : f ≠ d := apart hr fb bd
  have fe : f ≠ e := fun h => ndf (h.symm ▸ de)
  have fa : f ≠ a := fun h => cf.2.2 (h.symm ▸ ac)
  have dc : d ≠ c := fun h => ad.2.1 (h.symm ▸ ac)
  have ec : e ≠ c := apart hr ea ac
  have gd : g ≠ d := fun h => ndf (h ▸ gf)
  have ge : g ≠ e := fun h => ht ⟨e,a,c,ea,ac,h ▸ cg⟩
  let T : Finset V := {a,b,c,d,e,f,g}
  have sz : T.card = 7 := by
    simp [T,different hr ab,different hr ac,ad.1.symm,(different hr ea).symm,fa.symm,
      apart hr ac cg,different hr bc,different hr bd,(apart hr ea ab).symm,
      (different hr fb).symm,apart hr bc cg,dc.symm,ec.symm,cf.1.symm,
      different hr cg,different hr de,fd.symm,gd.symm,fe.symm,ge.symm,(different hr gf).symm]
  have two : (univ \ T).card = 2 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hn,sz]
  obtain ⟨u,v,_,rest⟩ := card_eq_two.mp two
  let x : ℕ → V
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | 5 => f
    | 6 => g
    | 7 => u
    | _ => v
  refine ⟨⟨V,inferInstance,r,k,hn,x,?_,ab,ac,bc,bd,de,ea,fb,cg,gf⟩⟩
  intro t
  have eq : T ∪ {u,v} = univ := by rw [← rest,union_sdiff_of_subset (subset_univ _)]
  have m : t ∈ T ∪ {u,v} := eq.symm ▸ mem_univ _
  simp only [T,mem_union,mem_insert,mem_singleton] at m
  change t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e ∨ t = f ∨ t = g ∨ t = u ∨ t = v
  simpa only [or_assoc] using m

end
end Triangle.Strict.Nine
