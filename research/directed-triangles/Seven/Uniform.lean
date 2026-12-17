import Seven.Names

/-! The directed seven-cycle with the seven forward two-step arcs.
The balance equations at its vertices determine the weights. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {n : ℕ} {a b c d e f g : V}

structure Circulant (r : V → V → Prop) (T : Finset V) (a b c d e f g : V) : Prop where
  names : Names T a b c d e f g
  ab : r a b
  ac : r a c
  bc : r b c
  bd : r b d
  cd : r c d
  ce : r c e
  de : r d e
  df : r d f
  ef : r e f
  eg : r e g
  fg : r f g
  fa : r f a
  ga : r g a
  gb : r g b

theorem full_columns (h : Balanced r T) :
    ∃ q : V → ℤ, (∃ u ∈ T, 0 < q u) ∧ ∀ x, ∑ u ∈ T, q u * entry r u x = 0 := by
  classical
  obtain ⟨S,hs,p,hp⟩ := charged_rows h
  obtain ⟨u,hu⟩ := hp.balanced.nonempty
  refine ⟨fun v => if v ∈ S then p v else 0,⟨u,hs hu,by simpa [hu] using hp.pos u hu⟩,?_⟩
  intro x
  have he : T.filter (· ∈ S) = S := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
  simp only [ite_mul,zero_mul,← sum_filter,he,hp.column x]

namespace Circulant
variable (w : Circulant r T a b c d e f g)
include w
omit [Fintype V] in
theorem rotate : Circulant r T b c d e f g a := by
  refine ⟨?_,w.bc,w.bd,w.cd,w.ce,w.de,w.df,w.ef,w.eg,w.fg,w.fa,w.ga,w.gb,w.ab,w.ac⟩
  intro x
  rw [w.names x]
  grind

theorem equal (k : SquareCore r n T) (x : V) :
    entry r a x + entry r b x + entry r c x + entry r d x + entry r e x +
      entry r f x + entry r g x = 0 := by
  classical
  obtain ⟨q,⟨u,hu,hpos⟩,col⟩ := full_columns k.balanced
  have he : T = {a,b,c,d,e,f,g} := by ext v; simp [w.names v]
  have hr := k.hr
  simp only [he,sum_insert,mem_insert,mem_singleton,or_self,not_false_eq_true,sum_singleton,
    different hr w.ab,different hr w.ac,apart hr w.ab w.bd,(apart hr w.ef w.fa).symm,
    (different hr w.fa).symm,(different hr w.ga).symm,different hr w.bc,different hr w.bd,
    apart hr w.bc w.ce,(apart hr w.fg w.gb).symm,(different hr w.gb).symm,
    different hr w.cd,different hr w.ce,apart hr w.cd w.df,(apart hr w.ga w.ac).symm,
    different hr w.de,different hr w.df,apart hr w.de w.eg,
    different hr w.ef,different hr w.eg,different hr w.fg] at col
  have get (i j l m t p s : V) (h : Circulant r T i j l m t p s) :
      entry r i i = 0 ∧ entry r j i = 0 ∧ entry r l i = 0 ∧ entry r m i = -1 ∧
      entry r t i = -1 ∧ entry r p i = 1 ∧ entry r s i = 1 :=
    ⟨entry_diag hr i,entry_rev hr h.ab,entry_rev hr h.ac,k.opposite h.df h.fa h.ab h.bd,
      k.opposite h.ef h.fa h.ac h.ce,entry_one.mpr h.fa,entry_one.mpr h.ga⟩
  have cola := col a
  obtain ⟨aa,ab,ac,ad,ae,af,ag⟩ := get _ _ _ _ _ _ _ w
  simp only [aa,ab,ac,ad,ae,af,ag,mul_zero,mul_one,mul_neg_one] at cola
  have colb := col b
  obtain ⟨bb,bc,bd,be,bf,bg,ba⟩ := get _ _ _ _ _ _ _ w.rotate
  simp only [bb,bc,bd,be,bf,bg,ba,mul_zero,mul_one,mul_neg_one] at colb
  have colc := col c
  obtain ⟨cc,cd,ce,cf,cg,ca,cb⟩ := get _ _ _ _ _ _ _ w.rotate.rotate
  simp only [cc,cd,ce,cf,cg,ca,cb,mul_zero,mul_one,mul_neg_one] at colc
  have cold := col d
  obtain ⟨dd,de,df,dg,da,db,dc⟩ := get _ _ _ _ _ _ _ w.rotate.rotate.rotate
  simp only [dd,de,df,dg,da,db,dc,mul_zero,mul_one,mul_neg_one] at cold
  have cole := col e
  obtain ⟨ee,ef,eg,ea,eb,ec,ed⟩ := get _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate
  simp only [ee,ef,eg,ea,eb,ec,ed,mul_zero,mul_one,mul_neg_one] at cole
  have colf := col f
  obtain ⟨ff,fg,fa,fb,fc,fd,fe⟩ := get _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate.rotate
  simp only [ff,fg,fa,fb,fc,fd,fe,mul_zero,mul_one,mul_neg_one] at colf
  have colg := col g
  obtain ⟨gg,ga,gb,gc,gd,ge,gf⟩ := get _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate.rotate.rotate
  simp only [gg,ga,gb,gc,gd,ge,gf,mul_zero,mul_one,mul_neg_one] at colg

  have qu : ∀ v ∈ T, q v = q a := by
    intro v hv
    rcases (w.names v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hq : q a ≠ 0 := (show 0 < q a by rw [← qu u hu];exact hpos).ne'
  obtain ⟨_,hb,hc,hd,he',hf,hg⟩ := w.names.all
  have hcol := col x
  rw [qu b hb,qu c hc,qu d hd,qu e he',qu f hf,qu g hg] at hcol
  simp only [← mul_add] at hcol
  have := (mul_eq_zero.mp hcol).resolve_left hq
  omega

end Circulant
end
end Triangle
