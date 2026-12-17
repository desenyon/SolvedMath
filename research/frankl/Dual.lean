import Matrix

/-! Simultaneous selection of two common laws. An infeasible joint
guarantee always has a certificate using a single test on each table
and a single target test. -/
open Finset
namespace Frankl.Joint
noncomputable section
variable {W V X Y : Type} [DecidableEq V] [Fintype X] [Fintype Y]
    {r : X → Finset V} {s : Y → Finset V} {C : W → Prop} {g h : W → V → ℝ}

def Fixed (r : X → Finset V) (s : Y → Finset V)
    (C : W → Prop) (g h : W → V → ℝ) : Prop :=
  ∃ p q, Common r p ∧ Common s q ∧
    ∀ w, C w → 0 ≤ mean (ground r) p (g w) + mean (ground s) q (h w)

def Adaptive (r : X → Finset V) (s : Y → Finset V)
    (C : W → Prop) (g h : W → V → ℝ) : Prop :=
  ∀ w, C w → ∃ p q, Common r p ∧ Common s q ∧
    0 ≤ mean (ground r) p (g w) + mean (ground s) q (h w)

def Certificate (r : X → Finset V) (s : Y → Finset V)
    (C : W → Prop) (g h : W → V → ℝ) : Prop :=
  ∃ w u v, C w ∧ Mass r u ∧ Mass s v ∧
    ∀ i ∈ ground r, ∀ j ∈ ground s,
       g w i + score r u i + (h w j + score s v j) < 0

abbrev TripleTest (W X Y : Type) := W × (X → ℝ) × (Y → ℝ)

def valid (r : X → Finset V) (s : Y → Finset V) (C : W → Prop) (a : TripleTest W X Y) :=
  C a.1 ∧ Mass r a.2.1 ∧ Mass s a.2.2

def test (r : X → Finset V) (s : Y → Finset V) (g h : W → V → ℝ)
    (a : TripleTest W X Y) :=
  both (fun i => g a.1 i + score r a.2.1 i) (fun j => h a.1 j + score s a.2.2 j)

theorem test_cone (r : X → Finset V) (s : Y → Finset V)
    (t : ConeOfTests C (fun w => both (g w) (h w))) :
    ConeOfTests (valid r s C) (test r s g h) := by
  rintro ⟨w,u,v⟩ ⟨w',u',v'⟩ ⟨a,b,c⟩ ⟨d,e,f⟩ i j hi hj
  obtain ⟨k,l,m⟩ := t w w' a d i j hi hj
  obtain ⟨o,p,q⟩ := mass_tests r u u' b e i j hi hj
  obtain ⟨o',p',q'⟩ := mass_tests s v v' c f i j hi hj
  refine ⟨⟨k,o,o'⟩,⟨l,p,p'⟩,?_⟩
  rintro ⟨x,y⟩
  have z := m (x,y)
  simp only [test,both,q,q'] at z ⊢
  linarith only [z]

theorem Adaptive.no_certificate (a : Adaptive r s C g h) (t : Table r) (e : Table s) :
    ¬Certificate r s C g h := by
  rintro ⟨w,u,v,c,m,n,z⟩
  obtain ⟨p,q,d,f,b⟩ := a w c
  obtain ⟨i,hi,k⟩ := law_max d.toLaw (fun i => g w i + score r u i) t
  obtain ⟨j,hj,l⟩ := law_max f.toLaw (fun j => h w j + score s v j) e
  rw [plus] at k l
  have dp : 0 ≤ mean (ground r) p (score r u) := d.safe _ m
  have fq : 0 ≤ mean (ground s) q (score s v) := f.safe _ n
  linarith only [b,k,l,dp,fq,z i hi j hj]

theorem separate (t : ConeOfTests C (fun w => both (g w) (h w)))
    (zero : ∃ w, C w ∧ (∀ i, g w i = 0) ∧ (∀ j, h w j = 0))
    (d : ¬Certificate r s C g h) : Fixed r s C g h := by
  obtain ⟨w0,h0,eg,eh⟩ := zero
  have a : Mass r (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have b : Mass s (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have ne : ∃ f, valid r s C f := ⟨⟨w0,_,_⟩,h0,a,b⟩
  have win (f) (hf : valid r s C f) : ∃ z ∈ ground r ×ˢ ground s, 0 ≤ test r s g h f z := by
    by_contra! no
    exact d ⟨f.1,_,_,hf.1,hf.2.1,hf.2.2,fun i hi j hj =>
      no (i,j) (mem_product.mpr ⟨hi,hj⟩)⟩
  obtain ⟨m,p,n,ok⟩ := (test_cone r s t).distribution _ ne win
  obtain ⟨l,o⟩ := laws p n
  have key (w u v) (cw : C w) (hu : Mass r u) (hv : Mass s v) :
      0 ≤ mean (ground r) (left r s m) (g w) + mean (ground r) (left r s m) (score r u) +
        (mean (ground s) (right r s m) (h w) + mean (ground s) (right r s m) (score s v)) := by
    have y : 0 ≤ mean (ground r ×ˢ ground s) m (test r s g h (w,u,v)) :=
      ok _ ⟨cw,hu,hv⟩
    rw [test,margins,plus,plus] at y
    exact y
  refine ⟨_,_,⟨l,?_⟩,⟨o,?_⟩,?_⟩
  · intro u hu
    have z := key _ _ _ h0 hu b
    simpa [mean,eg,eh,score] using z
  · intro v hv
    have z := key _ _ _ h0 a hv
    simpa [mean,eg,eh,score] using z
  intro w hw
  simpa [mean,score] using key _ _ _ hw a b

theorem duality (l : Table r) (o : Table s)
    (t : ConeOfTests C (fun w => both (g w) (h w)))
    (zero : ∃ w, C w ∧ (∀ i, g w i = 0) ∧ (∀ j, h w j = 0)) :
    (Fixed r s C g h ↔ Adaptive r s C g h) ∧
    (Fixed r s C g h ↔ ¬Certificate r s C g h) := by
  have win : Fixed r s C g h → Adaptive r s C g h := by
    rintro ⟨p,q,a,b,k⟩ w hw
    exact ⟨p,q,a,b,k w hw⟩
  have no : Adaptive r s C g h → ¬Certificate r s C g h := fun a => a.no_certificate l o
  exact ⟨⟨win,fun a => separate t zero (no a)⟩,⟨fun a => no (win a),separate t zero⟩⟩
end
end Frankl.Joint
