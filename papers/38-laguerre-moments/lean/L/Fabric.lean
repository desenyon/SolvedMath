module
public import L.Assemble
public import L.Slide
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology Layers Divided

theorem param_at {X : Type*} [TopologicalSpace X] {t : X} {a b : X → ℝ}
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) (ht : b t ∈ Ioo 0 Real.pi) :
    ContinuousAt (fun q => alpha (a q ^ 2) (b q ^ 2)) t ∧
    ContinuousAt (fun q => beta (a q ^ 2) (b q ^ 2)) t := by
  have hc := solve_ct (ha.pow 2) (hb.pow 2) 1 0
  have hd := solve_ct (ha.pow 2) (hb.pow 2) 0 1
  have hn := (dc_pos (a t) ht).ne'
  exact ⟨hd.snd.fst.div hc.snd.fst hn,hd.fst.div hc.snd.fst hn⟩

theorem shape_ct {X : Type*} [TopologicalSpace X] {t : X} {a b l j r : X → ℝ}
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) (hl : ContinuousAt l t)
    (hj : ContinuousAt j t) (hr : ContinuousAt r t) :
    ContinuousAt (fun q => Lift.shape (a q) (b q) (l q) (j q) (r q)) t := by
  have hc : ContinuousAt (fun q => 1-j q/16*b q^2*(1-l q^2)) t := by fun_prop
  have he := run_ct (ha.pow 2) (hb.pow 2) hc ((hb.mul hl).pow 2) hj hr
  have hg : ContinuousAt (fun q => Lift.residual (a q) (b q) (l q) (j q) (r q)) t := he
  unfold Lift.shape pitch
  fun_prop

theorem fabric_ct :
    ContinuousOn (fun u : ℝ × ℝ × ℝ => fabric u.1 u.2.1 u.2.2)
      (Ioo (-1) 1 ×ˢ Icc 0 1 ×ˢ Ioo 0 Real.pi) := by
  intro t ht
  have ha := meridian_joint (continuousAt_fst (p:=t)) continuousAt_snd.snd ht.1 ht.2.2
  obtain ⟨hj,hr⟩ := param_at ha continuousAt_snd.snd ht.2.2
  exact (shape_ct ha continuousAt_snd.snd continuousAt_snd.fst hj hr).continuousWithinAt

def FabricTest := ∀ p ∈ Ioo (-1) 1, ∀ b ∈ Ioo 0 Real.pi, ∃ v, ∀ l ∈ Icc (0:ℝ) 1,
    0 < (fabric p l b).re ∧ 0 < (back fabric p l b).re ∧
    Cert.Check (productZ fabric p l) (p/8) l b (Cert.allowance v l)

theorem FabricTest.film (h : FabricTest) : Film fabric := by
  refine ⟨fabric_ct,fun _ hp l _ _ hb => fabric_eq hp hb l,?_,?_⟩
  · intro p hp l hl b hb
    obtain ⟨v,hv⟩ := h p hp b hb
    exact ⟨(hv l hl).1,(hv l hl).2.1⟩
  intro p hp b hb
  obtain ⟨v,hv⟩ := h p hp b hb
  exact ⟨v,fun l hl => (hv l hl).2.2⟩

theorem FabricTest.interior (h : FabricTest) (m : ℕ) : Interior m :=
  h.film.profile.interior m
end Lag
