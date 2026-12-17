import Descent.Other

/-! Combine the finite classification with the three exclusion arguments.
Only the seven local vertices are labeled. The ambient order is arbitrary. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Skeleton
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {a b c d e f g : V}

set_option maxHeartbeats 1200000 in
theorem exclude (k : Skeleton r T) (l : Names T a b c d e f g)
    (ab : r a b) (ac : r a c) (bc : r b c) (bd : r b d)
    (de : r d e) (ea : r e a) (fb : r f b) (pat : Patterns r a b c d e f g) : False := by
  obtain ⟨cg,gf,pat⟩ := pat
  rcases pat with ⟨cd,eg,fa,fd⟩ | ⟨cd,dg,ef,fa,ge⟩ | ⟨dc,ec,fa,fd,fe⟩ |
    ⟨ec,ef,fa,gd⟩ | ⟨af,dc,fd,ge⟩ | ⟨af,ag,cd,fd,gd⟩ | ⟨ag,cd,dg,fe⟩
  · exact k.irregular l ab ac bc bd cd cg de ea eg fa fb fd gf
  · have names : Names T a b c d g e f := by intro v; rw [l v]; grind
    apply k.out_fork
    have anti (x y : V) (h : r x y) : ¬r y x := k.hr.asymmetric h
    have loop (x : V) : ¬r x x := k.hr.loopless x
    have tri (x y z : V) (h : r x y) (j : r y z) : ¬r z x :=
      fun m => k.ht ⟨x,y,z,h,j,m⟩
    intro x hx y hy z hz ne
    obtain ⟨hy,xy⟩ := mem_right.mp hy
    obtain ⟨hz,xz⟩ := mem_right.mp hz
    have := (names x).mp hx
    have := (names y).mp hy
    have := (names z).mp hz
    grind (splits := 120) only
  · exact k.nested l ab ac bc bd cg dc de ea ec fa fb fd fe gf
  · have names : Names T f a b c g e d := by intro v; rw [l v]; grind
    exact k.irregular names fa fb ab ac bc bd cg gf gd ef ea ec de
  · have names : Names T f b d c g a e := by intro v; rw [l v]; grind
    exact k.irregular names fb fd bd bc dc de cg gf ge af ab ac ea
  · have names : Names T b c d g f a e := by intro v; rw [l v]; grind
    exact k.nested names bc bd cd cg de gd gf fb fd ab ac ag af ea
  · have names : Names T b c d g f a e := by intro v; rw [l v]; grind
    exact k.irregular names bc bd cd cg dg de gf fb fe ab ac ag ea

theorem eight (k : Skeleton r T) : 8 ≤ T.card := by
  have tr := k.shortcut
  classical
  have h7 := seven_of_squares k.hr k.ht k.sq tr
  by_contra hsmall
  have hn : T.card = 7 := by omega
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac⟩ := tr
  obtain ⟨d,hd,e,he,bd,de,ea⟩ := k.sq a ha b hb ab
  obtain ⟨u,hu,f,hf,cu,uf,fb⟩ := k.sq b hb c hc bc
  have hr := k.hr
  have ad := mem_neutral.mp (Cycle.diagonal (show Cycle r a b d e from
    ⟨ab,bd,de,ea⟩) hr k.ht)
  have cf := mem_neutral.mp (Cycle.diagonal (show Cycle r c u f b from
    ⟨cu,uf,fb,bc⟩) hr k.ht)
  have ndf : ¬r d f := fun df => k.ht ⟨b,d,f,bd,df,fb⟩
  have fd : f ≠ d := apart hr fb bd
  have fe : f ≠ e := fun h => ndf (h.symm ▸ de)
  have fa : f ≠ a := fun h => cf.2.2 (h.symm ▸ ac)
  have dc : d ≠ c := fun h => ad.2.1 (h.symm ▸ ac)
  have ec : e ≠ c := apart hr ea ac
  let U : Finset V := {a,b,c,d,e,f}
  have hU : U ⊆ T := insert_subset ha (insert_subset hb (insert_subset hc
    (insert_subset hd (insert_subset he (singleton_subset_iff.mpr hf)))))
  have h6 : U.card = 6 := by
    simp [U,different hr ab,different hr ac,ad.1.symm,(different hr ea).symm,fa.symm,
      different hr bc,different hr bd,(apart hr ea ab).symm,(different hr fb).symm,
      dc.symm,ec.symm,cf.1.symm,different hr de,fd.symm,fe.symm]
  obtain ⟨g,hg,hgu⟩ := not_subset.mp (show ¬T ⊆ U from fun h => by
    have := card_le_card h
    omega)
  simp only [U,mem_insert,mem_singleton,not_or] at hgu
  obtain ⟨ga,gb,gc,gd,ge,gf⟩ := hgu
  have hT : T = {a,b,c,d,e,f,g} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (insert_subset hb (insert_subset hc (insert_subset hd
        (insert_subset he (insert_subset hf (singleton_subset_iff.mpr hg))))))
    simp [hn,different hr ab,different hr ac,ad.1.symm,(different hr ea).symm,fa.symm,
      different hr bc,different hr bd,(apart hr ea ab).symm,(different hr fb).symm,
      dc.symm,ec.symm,cf.1.symm,different hr de,fd.symm,fe.symm,
      Ne.symm ga,Ne.symm gb,Ne.symm gc,Ne.symm gd,Ne.symm ge,Ne.symm gf]
  have names : Names T a b c d e f g := by intro v; simp [hT]
  have path : (r c e ∧ r e f) ∨ (r c g ∧ r g f) := by
    rcases (names u).mp hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (hr.asymmetric ac cu)
    · exact False.elim (hr.asymmetric bc cu)
    · exact False.elim (hr.loopless _ cu)
    · exact False.elim (ndf uf)
    · exact .inl ⟨cu,uf⟩
    · exact False.elim (hr.loopless _ uf)
    · exact .inr ⟨cu,uf⟩
  exact k.exclude names ab ac bc bd de ea fb (k.patterns hT
    ⟨different hr ab,different hr ac,ad.1.symm,(different hr ea).symm,fa.symm,Ne.symm ga⟩
    ⟨different hr bc,different hr bd,(apart hr ea ab).symm,(different hr fb).symm,Ne.symm gb⟩
    ⟨dc.symm,ec.symm,cf.1.symm,Ne.symm gc⟩ ⟨different hr de,fd.symm,Ne.symm gd⟩ ⟨fe.symm,Ne.symm ge⟩
    (Ne.symm gf) ab ac bc bd de ea fb path)

end
end Triangle.Skeleton
